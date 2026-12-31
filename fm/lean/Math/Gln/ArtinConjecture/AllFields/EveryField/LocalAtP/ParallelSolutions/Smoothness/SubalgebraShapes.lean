import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Smoothness.ApproximateSolutions
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ChangeOfRings
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.Smo
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Function IsLocalRing
open scoped Matrix
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {H : Subgroup (𝔾 p)} {k : LimitField p} {Λ B R R' κ J : Type} [CommRing Λ] [CommRing B]
  [CommRing R] [CommRing R'] [Field κ] [Fintype J] {d : Exp J n} {P : Pl D J n R}

variable (n) in
structure Shape where
  ι : Type
  [fin : Fintype ι] [dec : DecidableEq ι]
  slot : Fin (n + 1) → Fin (n + 1) → Option ι
  (row col : ι → Fin (n + 1))
  eq : ∀ a, slot (row a) (col a) = a

variable (N : Shape n)
namespace Shape
attribute [instance] fin dec

def emb : (N.ι → R) →ₗ[R] Mat n R :=
  ⟨⟨fun a => .of fun i k => (N.slot i k).elim 0 a, fun a b => by ext i k; cases h : N.slot i k <;> simp [h]⟩, fun a b => by ext i k; cases h : N.slot i k <;> simp [h]⟩
def co : Mat n R →ₗ[R] N.ι → R := ⟨⟨fun m a => m (N.row a) (N.col a), fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem co_emb (a : N.ι → R) : N.co (N.emb a) = a := funext fun i => congrArg (Option.elim · 0 a) (N.eq i)
theorem map_emb (f : R → R') (z : f 0 = 0) (a) : (N.emb a).map f = N.emb (f ∘ a) := by ext i k; cases h : N.slot i k <;> simp [emb, h, z]

variable (R) in
def set : Set (Mat n R) := .range N.emb

variable (d) in
structure Normal (t : Fin n → R) (l : J → R) : Prop where
  conj : ∀ x y, scaledMul d t l x y = 1 → ∀ m ∈ N.set R, scaledMul d t l x (scaledMul d t l m y) ∈ N.set R
  mul : ∀ x y, x - 1 ∈ N.set R → y - 1 ∈ N.set R → scaledMul d t l x y - 1 ∈ N.set R
  inv : ∀ x y, scaledMul d t l x y = 1 → x - 1 ∈ N.set R → y - 1 ∈ N.set R
  tr : ∀ x ∈ N.set R, xᵀ ∈ N.set R
end Shape

variable (S k P) in
def Unr : Prop := ∀ g ∈ inertiaOff k.toSubgroup S.set, P.r g = 1

theorem Unr.map (h : Unr S k P) (f : R →+* R') : Unr S k (P.map f) := fun g m => by simp [h g m]

variable (d P) in
def cj (g : 𝔾 p) : Module.End R (Mat n R) :=
  ⟨⟨fun m => scaledMul d P.t P.l (P.r g) (scaledMul d P.t P.l m (P.r g⁻¹)), by simp [dmul_add_left, dmul_add_right]⟩, by simp [dmul_smul_left, dmul_smul_right]⟩
theorem conjugationEnd_apply (g m) : cj d P g m = scaledMul d P.t P.l (P.r g) (scaledMul d P.t P.l m (P.r g⁻¹)) := rfl

theorem isCont_dmul [Algebra Λ R] {T : Type} [TopologicalSpace T] {x y : T → Mat n R} (a : ∀ i k, IsCont Λ (x · i k)) (b : ∀ i k, IsCont Λ (y · i k)) {t l} (i k) :
    IsCont Λ fun g => scaledMul d t l (x g) (y g) i k := by
  simp only [dmul_apply_eq_sum]
  exact .sum _ fun m _ => ((IsCont.const _).mul (a i m)).mul (b m k)

section
variable [Algebra Λ R] (cx : IsHomomorphismSubgroupPair D H k) (h : IsPlainSolution d H Λ S P)
include cx h

theorem IsHomomorphismSubgroupPair.mul (a b : k.toSubgroup) : P.r (a * b : k.toSubgroup) = scaledMul d P.t P.l (P.r a) (P.r b) := by
  rw [Subgroup.coe_mul, h.mul _ (cx.eq.le a.2).1 _ (cx.eq.le b.2).1, star_of_mem (cx.eq.le a.2).2]
theorem IsHomomorphismSubgroupPair.cont (i j) : IsCont Λ fun g : k.toSubgroup => P.r g i j := (h.cont i j).comp (continuous_inclusion (cx.eq.le.trans inf_le_left))

theorem IsHomomorphismSubgroupPair.unr (ok : d.Ok) (f : R →+* κ) [IsLocalHom f] (ch : ∀ m : ℕ, (m : κ) = 0 → p ∣ m)
    (sq : ∀ g ∈ inertiaOff k.toSubgroup S.set, scaledMul d (f ∘ P.t) (f ∘ P.l) ((P.r g).map f - 1) ((P.r g).map f - 1) = 0) : Unr S k P := by
  intro g hg
  obtain ⟨w, a, b⟩ := id hg
  have : (D.L₀.toSubgroup.subgroupOf D.F).Normal := ⟨fun x h g => D.galois.conj_mem g g.2 x h⟩
  obtain ⟨m, m0, mem⟩ : ∃ m : ℕ, (m : κ) ≠ 0 ∧ g.1 ^ m ∈ D.L₀ :=
    ⟨_, mt (ch _) D.coprime, (D.L₀.toSubgroup.subgroupOf D.F).pow_index_mem ⟨g, cx.le_F g.2⟩⟩
  let r : k.toSubgroup →* ScaledMatrixAlgebra ok P.t P.l := ⟨⟨fun g => P.r g, h.junk 1 (by simp)⟩, cx.mul h⟩
  let F : ScaledMatrixAlgebra ok P.t P.l →+* ScaledMatrixAlgebra ok (f ∘ P.t) (f ∘ P.l) :=
    ⟨⟨⟨f.mapMatrix (m := Fin (n + 1)), f.mapMatrix.map_one⟩, fun _ _ => map_scaledMul f⟩, f.mapMatrix.map_zero, f.mapMatrix.map_add⟩
  have e : r (g ^ m) = 1 := h.unr ⟨g.1 ^ m, D.mem_K _ mem (by simp [Place.eps_eq_one_of_mem_I (fun h => a (S.isLevel.2 h)) b])⟩ ⟨w, a, pow_mem b m⟩
  have sq : (F (r g) - 1) * (F (r g) - 1) = 0 := sq g hg
  have u : ∃ z, F (∑ i ∈ Finset.range m, r g ^ i) * z = 1 := by
    have c := (Polynomial.irreducible_X_sub_C (1 : κ)).coprime_iff_not_dvd (n := ∑ i ∈ Finset.range m, .X ^ i) |>.2
      (by rw [Polynomial.dvd_iff_isRoot]; simpa using m0)
    obtain ⟨x, y, c⟩ := c.mul_left c
    rw [mul_comm y] at c
    exact ⟨y.aeval (F (r g)), by simpa [sq] using congrArg (Polynomial.aeval (F (r g))) c⟩
  have u : IsUnit (∑ i ∈ Finset.range m, r g ^ i) := (isScaledMulUnit_iff ok).1 (ok.unit_of_map f u)
  exact show r g = 1 from sub_eq_zero.1 (u.mul_right_eq_zero.1 (by rw [geom_sum_mul, ← map_pow, e, sub_self]))
end

theorem exists_ad [IsCNL R] (ok : d.Ok) (cx : IsHomomorphismSubgroupPair D H k) (h : IsPlainSolution d H R S P) (u : Unr S k P) (hp : (p : R) ∈ maximalIdeal R) (nm : N.Normal d P.t P.l) :
    ∃ ρ : MatRep k.toSubgroup N.ι R, ρ.IsRep R S.set ∧
      ∀ (κ : Type) [CommRing κ] (f : R →+* κ) (g : k.toSubgroup) a, cj d (P.map f) g (N.emb a) = N.emb ((ρ g).map f *ᵥ a) := by
  have r1 := h.junk 1 (by simp)
  let M (g : k.toSubgroup) := LinearMap.toMatrix' (N.co ∘ₗ cj d P g ∘ₗ N.emb)
  have e (g a) : N.emb (M g *ᵥ a) = cj d P g (N.emb a) := by
    obtain ⟨b, e⟩ : cj d P g (N.emb a) ∈ N.set R := nm.conj _ _ ((cx.mul h g g⁻¹).symm.trans (by simpa using r1)) _ ⟨a, rfl⟩
    simp only [M, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, ← e, N.co_emb]
  have ext {x y : Matrix N.ι N.ι R} (h : ∀ a, N.emb (x *ᵥ a) = N.emb (y *ᵥ a)) : x = y := Matrix.ext_iff_mulVec.2 fun a => LeftInverse.injective N.co_emb (h a)
  refine ⟨⟨⟨M, ext fun a => ?_⟩, fun g g' => ext fun a => ?_⟩, ⟨hp, fun i j => ?_, fun g m => ext fun a => ?_⟩, fun κ _ f g a => ?_⟩
  · simp [e, conjugationEnd_apply, r1, ok.one_mul, ok.mul_one]
  · simp only [← Matrix.mulVec_mulVec, e, conjugationEnd_apply, ← Subgroup.coe_inv, mul_inv_rev, cx.mul h, ok.assoc]
  · exact isCont_dmul (cx.cont h) (isCont_dmul (x := fun _ => N.emb (Pi.single j 1)) (y := fun g : k.toSubgroup => P.r g.1⁻¹) (fun _ _ => .const _)
      fun i j => (cx.cont h i j).comp continuous_inv) (N.row i) (N.col i)
  · simp [e, conjugationEnd_apply, u g m, show P.r g.1⁻¹ = 1 from u g⁻¹ (m.imp fun w h => ⟨h.1, w.I.inv_mem h.2⟩), ok.one_mul, ok.mul_one]
  refine LinearMap.congr_fun (f := cj d (P.map f) g ∘ₗ N.emb) (g := N.emb ∘ₗ ((M g).map f).mulVecLin) ((Pi.basisFun κ N.ι).ext fun i => ?_) a
  obtain ⟨b, hb⟩ : ∃ b, Pi.basisFun κ N.ι i = f ∘ b := ⟨Pi.single i 1, by ext; simp [Pi.single_apply]⟩
  have := congr(($(e g b)).map f)
  rw [conjugationEnd_apply, map_scaledMul, map_scaledMul, N.map_emb f f.map_zero, N.map_emb f f.map_zero] at this
  rw [hb]
  exact this.symm.trans (congrArg N.emb (funext (f.map_mulVec _ _)))

variable (S k B d) in
def IsUnobstructedInSubalgebra [Algebra B κ] (P : Pl D J n κ) : Prop :=
  ∃ π : Representation B k.toSubgroup (N.ι → κ), NoObs S π ∧ ∀ (g : k.toSubgroup) a, cj d P g (N.emb a) = N.emb (π g a)

theorem isUnobstructedInSubalgebra_of_free [IsCNL R] [IsDomain R] [IsCNL B] [Algebra B κ] (ok : d.Ok) (cx : IsHomomorphismSubgroupPair D H k) (lev : D.IsLevel A.set S) (h : IsPlainSolution d H R S P) (u : Unr S k P)
    (hp : (p : R) ∈ maximalIdeal R) (nm : N.Normal d P.t P.l) (F : Type) [Field F] [Algebra R F] [IsFractionRing R F]
    (fr : (P.map (algebraMap R F)).Free d H R S (N.set F)) (φ : R →+* B) [IsLocalHom φ] (inj : Injective ((algebraMap B κ).comp φ)) :
    IsUnobstructedInSubalgebra S k B d N (P.map ((algebraMap B κ).comp φ)) := by
  obtain ⟨ρ, hρ, ad⟩ := exists_ad N ok cx h u hp nm
  have hK : TotallyComplex k.toSubgroup := D.E.complex.mono (cx.eq.le.trans inf_le_right)
  have hS := cx.level lev
  refine ⟨(ρ.map φ).tensor κ, fun m v hv c t x y o => ?_, fun g a => (ad _ _ g a).trans (congrArg _ (matVec_map_algebraMap (R' := κ) ((ρ g).map φ) a))⟩
  have key (G : Subgroup (𝔾 p)) (e : G = H ⊓ D.E.E) (ρ : MatRep G N.ι R)
      (ad : ∀ (g : G) a, cj d (P.map (algebraMap R F)) g (N.emb a) = N.emb ((ρ g).map (algebraMap R F) *ᵥ a)) (y)
      (c : IsContCocycle R ((ρ.tate R).tensor F) (inertiaOff G S.set) y) (l : ∀ w ∈ S, w ∉ pPlaces p → y ∈ DiscreteCohomology.B1 ((ρ.tate R).tensor F) w.D) :
      y ∈ DiscreteCohomology.B1 ((ρ.tate R).tensor F) ⊤ := by
    subst e
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : (N.ι → F) → Mat n F →ₗ[F] F, ∀ x a, Φ x (N.emb a) = x ⬝ᵥ a :=
      ⟨fun x => dotProductEquiv F N.ι x ∘ₗ N.co, fun x a => congrArg (x ⬝ᵥ ·) (N.co_emb a)⟩
    have co {z : Mat n F → F} {x} (e : ∀ a, z (N.emb a) = x ⬝ᵥ a) (g a) : (P.map (algebraMap R F)).coadjointTateDual d H R g z (N.emb a) = (ρ.tate R).tensor F g x ⬝ᵥ a := by
      have := ad g⁻¹ a
      rw [conjugationEnd_apply, Subgroup.coe_inv, inv_inv] at this
      rw [Pl.coadjointTateDual, Pl.mul, this, e, ← MatRep.base_tensor (R' := F), ← MatRep.tate_base, MatRep.lin_apply, MatRep.tate_apply, Matrix.smul_mulVec,
        smul_dotProduct, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]; rfl
    obtain ⟨z, hz⟩ := fr (fun g => Φ (y g)) (by
      rintro _ ⟨a, rfl⟩
      simp only [co (hΦ _), hΦ, c.mul, add_dotProduct, implies_true, true_and]
      exact ⟨.sum _ fun i _ => (c.cont.apply i).mul (.const _), fun g m => by simp [c.unr g m]⟩) fun w a b => by
      obtain ⟨x, e⟩ := l w a b
      exact ⟨Φ x, by rintro _ ⟨a, rfl⟩ g m; rw [co (hΦ _), hΦ, hΦ, e g m, sub_dotProduct]⟩
    obtain ⟨x, e⟩ := (dotProductEquiv F N.ι).surjective (z ∘ₗ N.emb)
    have e (a) : z (N.emb a) = x ⬝ᵥ a := LinearMap.congr_fun e.symm a
    exact ⟨x, fun g _ => dotProduct_eq _ _ fun a => by rw [← hΦ, hz _ ⟨a, rfl⟩, co e, e, sub_dotProduct]⟩
  obtain ⟨a, a0, kill⟩ := Sha.exists_kills (v := v) (Z := {i | v i ∈ pPlaces p}) hK hS (hρ.tate hS.2) F fun y c l => key _ cx.eq ρ (ad _ _) y c fun w a b => by
    obtain ⟨i, g, m, rfl⟩ := hv.surj w a
    obtain ⟨x, e⟩ := l i (mt Place.smul_mem_pPlaces.2 b)
    exact ⟨_, c.trivial_smul (z := v i) e ⟨g, m⟩⟩
  obtain ⟨u, m, s⟩ := (o.map (LinearMap.mulLeft B (algebraMap B κ (φ a))⁻¹)).solve hK hS hv (hρ.localHom φ) (kill.tate hρ φ)
  have e (x) : φ a • (LinearMap.mulLeft B (algebraMap B κ (φ a))⁻¹).compLeft N.ι x = (1 : B) • x :=
    funext fun i => ((Algebra.smul_def _ _).trans (mul_inv_cancel_left₀ ((map_ne_zero_iff _ inj).2 a0) (x i))).trans (one_smul B _).symm
  exact ⟨u, m, s.cont, s.unr, by simpa only [e] using s.rel, by simpa only [e] using s.loc⟩

end ArtinAllFields.EF.LocalAtP.Smo
