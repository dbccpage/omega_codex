import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.GaloisSelmerDeterminant
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Plucker.VolumeDefs
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
open Matrix Lines Function Rep Expansion
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A A₀ R P O k ν ι σ : Type} [CommRing A] [CA.IsCNL A] [CommRing A₀] [CA.IsCNL A₀] [CommRing R] [Algebra A₀ R]
  [CommRing P] [CommRing O] [Algebra A O] [CommRing k] [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {S : Set (Place p)} {Q : ι → Marked p}

def Moves (W : MatRep K.toSubgroup ν R) : Prop := ∀ v ∈ pPlaces p, ∀ j, ∃ (g : K.toSubgroup) (a : ν → R), g.1 ∈ v.D ∧ a ᵥ* (W g - 1) = Pi.single j 1

def chainSemilinearMap (F : R →+* P) : Chain K R ν →ₛₗ[F] Chain K P ν := ⟨⟨Chain.map F, fun _ _ => by ext; simp [Chain.map]⟩, fun _ _ => by ext; simp [Chain.map]⟩

theorem Moves.cycles_le {W : MatRep K.toSubgroup ν R} (h : Moves W) (F : R →+* P) : cycles (W.map F) ≤ .span P (.range fun c : cycles W => chainSemilinearMap F c.1) := by
  refine Submodule.span_le.2 fun c ⟨v, hv, hc⟩ => ?_
  choose g a m e using h v hv
  have rs {R : Type} [CommRing R] (U : K.toSubgroup → Matrix ν ν R) (g a) : Vec.row U (.single g a) = a ᵥ* U g := by simp [Vec.row]
  let pr : Module.End P (Chain K P ν) := 1 - Fintype.linearCombination P (fun j => chainSemilinearMap F (.single (g j) (a j))) ∘ₗ Vec.row fun g => W.map F g - 1
  have : pr c = c := sub_eq_self.2 ((congrArg _ hc.zero).trans (Fintype.linearCombination P _).map_zero)
  rw [← this, ← c.sum_single, map_finsuppSum]
  refine Submodule.sum_mem _ fun x hx => ?_
  beta_reduce
  rw [pi_eq_sum_univ' (c x), Finsupp.single_finset_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← Finsupp.smul_single, pr.map_smul]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨.single x (Pi.single i 1) - ∑ j, (W x - 1) i j • .single (g j) (a j), Submodule.subset_span ⟨v, hv, ?_, ?_⟩⟩, ?_⟩)
  · exact (Finsupp.supported (ν → R) R {g : K.toSubgroup | g.1 ∈ v.D}).sub_mem (Finsupp.single_mem_supported _ _ (hc.mem x hx))
      (sum_mem fun j _ => Submodule.smul_mem _ _ (Finsupp.single_mem_supported _ _ (m j)))
  · change Vec.row (R := R) (ν := ν) (n := ν) (fun g => W g - 1) _ = 0
    simp only [_root_.map_sub, map_sum, _root_.map_smul, rs, e, ← pi_eq_sum_univ', single_one_vecMul]; exact sub_self _
  · simp only [_root_.map_sub, map_sum, map_smulₛₗ]
    refine congrArg₂ (· - ·) ((Finsupp.mapRange_single (hf := by ext; simp)).trans (congrArg (Finsupp.single x) ?_)) (Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_)
    · ext; simp [Pi.single_apply]
    · simp [rs, Matrix.one_apply]

theorem det_sum {V α : Type} [AddCommGroup V] [Module R V] (B : Matrix ι (ι ⊕ σ) R) (L : V →ₗ[R] ι ⊕ σ → R) (s : σ → Finset α) (a : σ → α → R) (e : α → V) :
    (fromRows B (of fun k => L (∑ i ∈ s k, a k i • e i))).det = ∑ r ∈ Fintype.piFinset s, (∏ k, a k (r k)) * (fromRows B (of fun k => L (e (r k)))).det :=
  let Φ := ((detRowAlternating (R := R) (n := ι ⊕ σ)).toMultilinearMap.currySum fun i => B i).compLinearMap fun _ => L
  (Φ.map_sum_finset _ s).trans (Finset.sum_congr rfl fun _ _ => Φ.map_smul_univ _ _)

open PowerSeries (constantCoeff) in
theorem lead_detAt [IsLocalRing R] (hS : Tame K S) (hQ : IsNew K S Q) {V : MatRep K.toSubgroup ν A₀} {T} (eT : S ∪ primes K Q = T) (hV : V.IsRep A₀ T)
    (mv : Moves (V.base R)) (M : GModel A₀ V T (T \ pPlaces p) (Fin (half K ν))) (f : R →+* O) (j : A₀ →+* A) [IsLocalHom j]
    (hj : ∀ a, f (algebraMap A₀ R a) = algebraMap A O (j a)) {W} (eW : (V.base R).map f = W) {l : ι → ν → R} {X Y : ι → R}
    (hl : ∀ i, IsLineMat (V.base R (inK K (Q i).τ)) (V.base R (inK K (Q i).φ)) (l i) (X i) (Y i)) (hf : ∀ i, f (X i) = 0 ∧ f (Y i) = 0) (g : O →+* k) :
    ∃ N : LModel A W S Q, ∀ (u : k) (B : Finset ι → Matrix ι (ι ⊕ Fin (half K ν)) k) (L : Chain K k ν →ₗ[k] _ → k),
      (∀ c, (∀ i, c i ∈ cycles W) → ∀ J, g (N.num Q (fun i => f ∘ l i) c J) = u * (fromRows (B J) (of fun i => L (Chain.map g (c i)))).det) →
      ∀ F : R →+* PowerSeries k, (∀ r, constantCoeff (F r) = g (f r)) → ∀ x y : ι → k, (∀ i, Expansion.Lead 1 (F (X i)) (x i)) → (∀ i, Expansion.Lead 1 (F (Y i)) (y i)) →
      ∀ c, (∀ i, c i ∈ cycles (V.map (F.comp (algebraMap A₀ R)))) → Expansion.Lead (Fintype.card ι) (M.detAt (F.comp (algebraMap A₀ R)) c)
        (form (fun J => u * (fromRows (B J) (of fun i => L (Chain.map constantCoeff (c i)))).det) x y) := by
  subst eT eW
  obtain ⟨_, f, rfl⟩ : ∃ (_ : Algebra A₀ O) (g : R →ₐ[A₀] O), g.toRingHom = f := let i := (f.comp (algebraMap A₀ R)).toAlgebra; ⟨i, ⟨f, fun _ => rfl⟩, rfl⟩
  obtain ⟨M₁, e₁⟩ : ∃ M₁ : GModel A₀ (V.base R) (S ∪ primes K Q) ((S ∪ primes K Q) \ pPlaces p) (Fin (half K ν)),
    ∀ (F : R →+* PowerSeries k) c, M.detAt (F.comp (algebraMap A₀ R)) c = M₁.detAt F c := ⟨⟨M.z, M.mem, M.n, _, _, M.presents.base_symbol R⟩, fun _ _ => rfl⟩
  obtain ⟨M₂, e₂⟩ := M₁.hasExpansion hS hQ (hV.base R) hl f hf
  obtain ⟨N, e₃⟩ := KuriharaNumbers.Gal.exists_top (ArtinSoluble.Bundle.level hS.level Q) (PluckerModels.stable_tame hS.level) (fun _ a => .inl a.1) ((hV.base R).map f) M₂ j
    fun a => (f.commutes a).symm.trans (hj a)
  refine ⟨N, fun u B L H F hF x y hx hy c hc => ?_⟩
  choose a ha using fun i => Finsupp.mem_span_range_iff_exists_finsupp.1 (mv.cycles_le F (hc i))
  obtain rfl := funext ha
  have key (r : Fin (half K ν) → cycles (V.base R)) : Expansion.Lead (Fintype.card ι) (M₁.detAt F fun i => chainSemilinearMap F (r i).1)
      (form (fun J => u * (fromRows (B J) (of fun i => L (chainSemilinearMap (constantCoeff (R := k)) (chainSemilinearMap F (r i).1)))).det) x y) := by
    refine (congrArg₂ (fun a d => Expansion.Lead _ a (form d x y)) ?_ (funext fun J => ?_)).mp (((e₂ (r ·) fun i => (r i).2).map g).lead F hF hx hy)
    · rw [GModel.det, GModel.detAt, F.map_det]; congr 1; refine Matrix.ext ?_; rintro (i | i) j
      exacts [rfl, (congrFun (PluckerModels.row_map F (r i).1) j).symm]
    · have (c : Chain K R ν) : chainSemilinearMap (constantCoeff (R := k)) (chainSemilinearMap F c) = Chain.map g (Chain.map f.toRingHom c) := by ext; exact hF _
      simp only [this]
      exact (congrArg g (e₃ _).symm).trans (H _ (fun i => map_mem_cycles (r i).2 _) J)
  choose z z1 z2 using key
  refine ⟨∑ r ∈ Fintype.piFinset fun i => (a i).support, (∏ i, a i (r i)) * z r, ?_, ?_⟩
  · rw [e₁, Finset.mul_sum]
    refine (det_sum (M₁.B.map F) (Vec.row fun g => (M₁.u (M₁.z, g • M₁.z)).map F) _ (a · ·) _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_left_comm, ← z1]; rfl
  · have (i : Fin (half K ν)) : Chain.map (constantCoeff (R := k)) ((a i).sum fun c t => t • chainSemilinearMap F c.1) = ∑ c ∈ (a i).support, constantCoeff (a i c) • chainSemilinearMap (constantCoeff (R := k)) (chainSemilinearMap F c.1) :=
      (map_sum (chainSemilinearMap (K := K) (ν := ν) (constantCoeff (R := k))) ..).trans (by simp only [map_smulₛₗ])
    simp only [this, det_sum]
    simp only [map_sum, _root_.map_mul, map_prod, z2, form, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

theorem map_detAt {W : MatRep K.toSubgroup ν O} {T Z} (M : GModel A W T Z σ) (f : O →+* R) (F : R →+* P) (c) :
    F (M.detAt f c) = M.detAt (F.comp f) fun i => Chain.map F (c i) := by
  rw [GModel.detAt, GModel.detAt, F.map_det]; congr 1; ext (i | i) j
  exacts [rfl, (congrFun (PluckerModels.row_map (u := fun t => (M.u t).map f) F (c i)) j).symm]

end ArtinSoluble.L.LagrangianBundles.Tr.ResidualPrimitiveTensor
