import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.ModelEigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RatioDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.Basic
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Diagonal
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ModelExistence₂
open ArtinSoluble ArtinSoluble.CA IsLocalRing Gal RankInduction₂ MC.GreenLemmaOverField.ModelEigenvalues
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {O B B' : Type} [CommRing O] [CommRing B] [CommRing B'] {E : Scal O} {R : ArtinLocalAlgebra E.κ}

theorem exists_root {Q : Polynomial R} (s : (Q.map R.r.toRingHom).Separable) {α} (h : (Q.map R.r.toRingHom).IsRoot α) : ∃ β, R.r β = α ∧ Q.IsRoot β := by
  have e (Q : Polynomial R) : R.r (Q.eval (algebraMap _ R α)) = (Q.map R.r.toRingHom).eval α :=
    (Q.eval_map_apply R.r.toRingHom _).symm.trans (congrArg (Polynomial.eval · _) (R.r.commutes α))
  obtain ⟨β, ⟨n, r⟩, -⟩ := Polynomial.existsUnique_nilpotent_sub_and_aeval_eq_zero (P := Q) (x := algebraMap _ R α) (Form.nil_of_r ((e Q).trans h))
    (Lat.unit_iff_r.2 ((e _).trans_ne (by rw [← Polynomial.derivative_map]; exact s.aeval_derivative_ne_zero h)))
  have := (n.map R.r).eq_zero
  rw [map_sub, R.r.commutes, sub_eq_zero] at this
  exact ⟨β, this.symm, r⟩

theorem exists_ring {U G : Type} [CommRing U] [Algebra O U] [Group G] [TopologicalSpace G] (x : Tay E U R) (l : IsLocalHom x.pt) {η : G →* R} (c : IsCont E.Λ η)
    (one : ∀ g, R.r (η g) = 1) {β : R} {α : E.Λ} (e : R.r β = algebraMap _ _ α) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (_ : Algebra O B) (_ : Algebra E.Λ B) (i : B →ₐ[E.Λ] R) (res : B →+* E.Λ) (f : U →ₐ[O] B) (η' : G →* Bˣ) (b : B),
      Module.Finite E.Λ B ∧ IsLocalHom (algebraMap E.Λ B) ∧ IsLocalHom res ∧ IsLocalHom f ∧ Function.Injective i ∧ (∀ a, R.r (i a) = algebraMap _ _ (res a)) ∧
      (∀ a, i (f a) = x.f a) ∧ (∀ g, i (η' g) = η g) ∧ i b = β := by
  obtain ⟨M, fg, m, -⟩ := c
  obtain ⟨B, fin, cnl, -, mx, mb, un, r⟩ := x.bdd.ring (b := fun o : Option G => o.elim β η) (e := fun o => o.elim α 1)
    ⟨Option.rec e fun g => (one g).trans (map_one _).symm, _, fg.sup (Submodule.fg_span_singleton β),
      Option.rec (Submodule.mem_sup_right (Submodule.mem_span_singleton_self β)) fun g => Submodule.mem_sup_left (m g)⟩
  choose r hr using r
  have inj := FaithfulSMul.algebraMap_injective E.Λ E.κ
  let res : B →+* E.Λ := .mk' ⟨⟨r, inj (by rw [← hr]; simp)⟩, fun a b => inj (by simp [← hr])⟩ fun a b => inj (by simp [← hr])
  exact ⟨B, inferInstance, cnl, inferInstance, inferInstance, B.val, res, x.f.codRestrict (B.restrictScalars O) mx, (η.codRestrict B fun g => mb (some g)).toHomUnits,
    ⟨β, mb none⟩, fin, ⟨fun a => (un _ a (Lat.r_const a)).1⟩, ⟨fun a => (un a _ (hr a)).2⟩, ⟨fun a h => l.1 _ ((un _ _ (x.res a)).1 h)⟩, Subtype.val_injective, hr,
    fun _ => rfl, fun _ => rfl, rfl⟩

theorem exists_power [IsCNL B] [PComplete p B] {β : B} (h : β - 1 ∈ maximalIdeal B) (s : Bool) :
    ∃ ψ : Multiplicative ℤ_[p] →* Bˣ, (∀ g, (ψ g).1 - 1 ∈ maximalIdeal B) ∧ ψ (.ofAdd (if s then 1 else -1)) = β := by
  obtain ⟨e, _, -, x, -⟩ := MC.Annihilation.exists_eval h
  obtain ⟨ψ, a, b⟩ : ∃ ψ : Multiplicative ℤ_[p] →* Bˣ, (∀ g, (ψ g).1 - 1 ∈ maximalIdeal B) ∧ ψ (.ofAdd 1) = β :=
    ⟨(Units.map e.toMonoidHom).comp (MC.onePow B), fun g => by simpa using map_nonunit e _ (An.Two.Aux.onePow_mem B g),
      by simpa [x] using congrArg e (MC.Annihilation.onePow_nat (p := p) 1)⟩
  cases s
  exacts [⟨ψ.comp invMonoidHom, fun _ => a _, by simpa using b⟩, ⟨ψ, a, b⟩]

theorem cycle_map {G ι : Type} [Fintype ι] [DecidableEq ι] {c : MC.Form G ι B} {r : G → Matrix ι ι B} (h : ∀ v, c.val (fun g => r g *ᵥ v - v) = 0) (a : B →+* B')
    {r' : G → Matrix ι ι B'} (e : ∀ g i k, a (r g i k) = r' g i k) (v) : (c.map a).val (fun g => r' g *ᵥ v - v) = 0 := by
  have : (fun g => r' g *ᵥ v - v) = ∑ k, v k • fun g i => a ((r g *ᵥ Pi.single k 1 - Pi.single k 1 : ι → B) i) := by
    ext g i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, e, mul_sub, mul_comm]
  rw [this]
  exact (LinearMap.ker (MC.Annihilation.lin (c.map a))).sum_smul_mem _ fun k _ => (MC.Annihilation.map_val a c _).symm.trans ((congrArg a (h _)).trans a.map_zero)

theorem isLocal {U : Type} [CommRing U] [IsLocalRing U] [Algebra O U] [IsLocalRing B] [Algebra O B] [Module.Finite O B] (z : U →ₐ[O] B) : IsLocalHom z := by
  have i : z.toRingHom.IsIntegral := .tower_top (algebraMap O U) _ (by
    rw [show z.toRingHom.comp _ = _ from z.comp_algebraMap]; exact fun a => Algebra.IsIntegral.isIntegral a)
  have := eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i (maximalIdeal B))
  exact ⟨fun a u => by_contra fun h => this.ge h u⟩

variable {D : Setting p} {S : D.K.Lev} {n : ℕ}

theorem mat_map {U : Type} (P : Pl D Empty n U) {f : U → B} {f' : U → B'} (i : B →+* B') (e : ∀ a, i (f a) = f' a) (g) : ((P.map f).mat g).map i = (P.map f').mat g := by
  obtain rfl : i ∘ f = f' := funext e
  exact map_toMat ..

variable [IsScal p O]

theorem exists_rep [IsCNL B] [Algebra O B] {f : PlainUniversalRingEmpty O D n →ₐ[O] B} (_ : IsLocalHom f) (l : plainSolutionIdeal O 0 D.F S ≤ RingHom.ker f) (hp : (p : B) ∈ maximalIdeal B) :
    ∃ y : MatRep D.K.G (Fin (n + 1)) B, ⇑y = ((uP O D Empty n).map f).mat ∧ y.IsRep B S.set ∧ ∀ g i k, (y g - 1) i k ∈ maximalIdeal B := by
  have s := (Std.plainSolutionIdeal_le ⟨isAssociativeExponents_zero, .inr rfl⟩ f).1 l
  have m := Pl.uP_mem f
  generalize (uP O D Empty n).map f = P at s m
  have e (g) : P.mat g = toMat P.t (P.r g) := by rw [Sol.mat, s.x]
  have one {g : D.K.G} (h : P.r g = 1) : toMat P.t (P.r g) = 1 := by rw [h, toMat_one]
  refine ⟨⟨⟨fun g => toMat P.t (P.r g), one (s.junk _ (.inr (.inl rfl)))⟩, fun g h => ?_⟩, (funext e).symm,
    ⟨hp, fun i k => (IsCont.const _).mul ((s.cont i k).comp (continuous_inclusion D.K_le_F)), fun g h => one (s.unr g h)⟩, fun g i k => ?_⟩
  · have : P.r ↑(g * h) = scaledMul 0 P.t P.l (P.r g) (P.r h) := (s.mul _ (D.K_le_F g.2) _ (D.K_le_F h.2)).trans (congrArg _ (star_of_mem (D.K.le g.2)))
    simp only [this, dmul_zero_exp_eq_omul, toMat_orderMul]
  · change toMat P.t (P.r g) i k - _ ∈ _
    rw [← toMat_one (t := P.t), toMat_apply, toMat_apply, ← mul_sub]
    exact Ideal.mul_mem_left _ _ (m (.inr (.inr (g, i, k))))

theorem separable {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (loc : IsLocalHom z) (l : plainSolutionIdeal O 0 D.F S ≤ RingHom.ker z) {φ g : D.K.G} 
    (ap : ∃ a : Fin (n + 1) → E.Λ, (((uP O D Empty n).map z).mat φ).charpoly = ∏ i, (.X - .C (a i)) ∧ ∀ k > 0, Function.Injective (a · ^ k)) {e : ℕ} (pos : 0 < e)
    (h : (φ ^ e)⁻¹ * g ∈ (Subgroup.normalClosure (inertiaOff D.K.G S.set)).topologicalClosure) :
    ((((uP O D Empty n).map z).mat g).charpoly.map (algebraMap _ E.κ)).Separable := by
  obtain ⟨y, eq, r, -⟩ := exists_rep loc l (by simpa using map_nonunit (algebraMap O E.Λ) _ (IsScal.p_mem (p := p)))
  obtain ⟨a, c, inj⟩ := ap
  have k : y _ = 1 := Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal (N := y.ker) r.unr) (by
    change IsClosed {g | y g = 1}
    simp only [← Matrix.ext_iff, Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => (r.cont i j).isClosed_eq (.const _)) h
  have inj : Function.Injective fun i => algebraMap _ E.κ (a i) ^ e := by
    simp only [← map_pow]; exact (FaithfulSMul.algebraMap_injective ..).comp (inj e pos)
  rw [← eq] at c ⊢
  rw [← mul_inv_cancel_left (φ ^ e) g, map_mul, k, mul_one, map_pow, ← Matrix.charpoly_map, Matrix.map_pow, charpoly_pow (fun i => ?_) inj]
  · exact Polynomial.separable_prod_X_sub_C_iff.2 inj
  · rw [Matrix.charpoly_map, c]
    exact .map (Polynomial.dvd_iff_isRoot.1 (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))

theorem sub_dvd [Algebra O B] (z : PlainUniversalRingEmpty O D n →ₐ[O] B) {c k} (h : c + k ≤ n) (t : ∀ j : Fin n, j.1 ∈ ends c k → z ((uP O D Empty n).t j) = 0) (g) :
    (((uP O D Empty k).map (z.comp (subSolutionHom O D n c k))).mat g).charpoly ∣ (((uP O D Empty n).map z).mat g).charpoly := by
  have e {n} (M : Gal.Mat n B) : M.charpoly = Polynomial.compRingHom (.X + .C (-1)) (M - 1).charpoly := by
    have := (M - 1).charpoly_sub_scalar (-1)
    rwa [map_neg, map_one, sub_neg_eq_add, sub_add_cancel] at this
  have key {U : Type} [CommRing U] (z : U →+* B) (P : Pl D Empty n U) (t : Summands₂.Ends c k (z ∘ P.t)) : (((P.sub c k).mat g).map z).charpoly ∣ ((P.map z).mat g).charpoly := by
    have d := t.dvd h ((P.x g).y.map z)
    conv_lhs at d => rw [Summands₂.toMat_sub h, ← map_toMat]
    rw [e, e (Sol.mat _ _), show (P.sub c k).mat g = _ from Summands₂.toMat_sub (t := P.t) h (P.x g).y]
    exact map_dvd _ d
  rw [← mat_map _ (f := subSolutionHom O D n c k) (f' := z.comp _) z.toRingHom fun _ => rfl, subSolutionHom, Pl.map_hom (Pl.sub_mem Pl.uP_mem' h)]
  exact key z.toRingHom (uP O D Empty n) t

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ModelExistence₂
