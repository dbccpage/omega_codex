import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.ZetaOnEnds
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.CountingLattices
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.AdelicParabolic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta
open Matrix Ch ArtinAllFields.Cx
open scoped TensorProduct
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}

private theorem isClassFn_eps [NumberField.IsTotallyComplex K] (le : wild p K ⊆ S) (nil : IsNilpotent (p : R)) : IsClassFn S (eps p (.univ : Set (Pl K)) R) := by
  refine ⟨eps_smooth _ nil, fun x u => ?_, fun x u k => by rw [map_mul, eps_unit _ _ le k, mul_one]⟩
  simpa [eps, Lc.part_empty] using eps_princ (p := p) (R := R) .univ u

private theorem exists_inverse {Γ Γ' I J A B : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B}
    {f : Φ.Ch →ₗ[R] Ψ.Ch} (h : IsHom 0 f) (bij : Function.Bijective f) : ∃ j : Ψ.Ch →ₗ[R] Φ.Ch, IsHom 0 j ∧ ∀ x, f (j x) = x := by
  obtain ⟨j, e⟩ : ∃ j : Ψ.Ch →ₗ[R] Φ.Ch, ∀ x, f (j x) = x := ⟨(LinearEquiv.ofBijective f bij).symm, (LinearEquiv.ofBijective f bij).apply_symm_apply⟩
  refine ⟨j, ⟨fun n x m => ?_, fun x => bij.1 (by rw [← h.comm, e, e])⟩, e⟩
  let u : ℤ → R := fun i => if i = n then 1 else 0
  have k (y) : Φ.scale u y ∈ DifferentialGrading.X n ∧ f (Φ.scale u y) = Ψ.scale u (f y) := by
    induction y using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a.2, b.2, add_mem a.1 b.1, and_self]
    | of s a _ =>
      have m : Φ.of s a ∈ DifferentialGrading.X (s.length - 1) := Sys.of_mem (by simp)
      rw [Sys.scale_apply u m, Sys.scale_apply u (h.deg m), add_zero]
      dsimp only [u]; split_ifs with l
      · simpa [l] using m
      · simp
  rw [add_zero, ← bij.1 (a₂ := j x) ((k (j x)).2.trans (by simp [e, Sys.scale_apply _ m, u]))]
  exact (k _).1

private theorem ladder {B E M L T : Type} [AddCommGroup B] [AddCommGroup E] [AddCommGroup M] [AddCommGroup L] [AddCommGroup T] [Module R B] [Module R E]
    [Module R M] [Module R L] [Module R T] [DifferentialGrading B] [DifferentialGrading E] [DifferentialGrading M] [DifferentialGrading L] [DifferentialGrading T] {e : ℤ} {u : R} {i : E →ₗ[R] B} {f : B →ₗ[R] T} {f₁ : E →ₗ[R] M}
    {f₂ : M →ₗ[R] L} {f₃ : L →ₗ[R] T} {zB : B →ₗ[R] B} {zE : E →ₗ[R] E} {zM zM' : M →ₗ[R] M} {zL : L →ₗ[R] L} {zT : T →ₗ[R] T}
    (h₁ : IsHom e f₁) (h₂ : IsHom 0 f₂) (h₃ : IsHom 0 f₃) (dg : IsDifferentialGraded R T) (inv : ∃ j : B →ₗ[R] E, IsHom 0 j ∧ ∀ x, i (j x) = x)
    (e₁ : f ∘ₗ i = f₃ ∘ₗ f₂ ∘ₗ f₁) (e₂ : zB ∘ₗ i = i ∘ₗ zE) (k₁ : Htpy R e (f₁ ∘ zE) (zM ∘ f₁)) (k : Htpy R 0 zM zM')
    (k₂ : Htpy R 0 (f₂ ∘ zM') (⇑(u • zL) ∘ f₂)) (k₃ : Htpy R 0 (f₃ ∘ zL) (zT ∘ f₃)) : Htpy R e (f ∘ zB) (⇑(u • zT) ∘ f) := by
  have a := ((k.left h₂).trans k₂).left h₃
  have c := (k₃.smul dg u).right h₂
  simp only [Function.comp_def, LinearMap.smul_apply, map_smul] at a c
  have t := (((k₁.left h₂).left h₃).cast (by simp)).trans ((a.trans c).right h₁)
  obtain ⟨j, hj, e⟩ := inv
  refine ((t.right hj).cast (by simp)).congr fun x => ?_
  simp only [LinearMap.ext_iff, LinearMap.comp_apply] at e₁ e₂
  simp only [Function.comp_apply, ← e₁, ← e₂, e, LinearMap.smul_apply]

def HasBdry (κ : X.KroneckerData R) (S : Set (Pl K)) (n : ℕ) (b : Bool) (c : R) : Prop :=
    ∀ (H : Hyp n R X S) χ, H.Ok χ → ∀ S', IsLev p S' → S ⊆ S' → ∀ (ι : Type) [Fintype ι] (la : (Af K)ˣ → R) (la₁ la₂ : ι → (Af K)ˣ → R),
      (∀ i, IsClassFn S' (la₁ i) ∧ IsClassFn S' (la₂ i)) → (∀ x y, la (x * y) = ∑ i, la₁ i x * la₂ i y) →
      Htpy R (-(deg K * n : ℕ)) (H.endMap χ b ∘ X.zeta S' (kernel κ _ _) la (H.edge χ b))
        (⇑(c • ∑ i, TensorProduct.map (X.zeta S' (kernel κ n n) (fun x => eps p .univ R x⁻¹ * la₁ i x) H.low)
          (X.zeta S' (kernel κ 1 1) (la₂ i) (X.one S χ))) ∘ H.endMap χ b)

private theorem of_trace (κ : X.KroneckerData R) {b T} {r : R} (g : IsNilpotent (p : R) ∧ n ≠ 0) (hT : Bd.IsRadTrace X b T) (hr : Bd.HasPeriod X b T r)
    (ex : (Bd.parSite n R X b).IsExact (kernel κ _ _ - Bd.inflKer X b T (Bd.prodKer (kernel κ n n) (kernel κ 1 1)))) :
    ∃ u : ℤ_[p]ˣ, ∀ S, HasBdry κ S n b (u.val • r) := by
  have : NeZero n := ⟨g.2⟩
  obtain ⟨f, hf, kun⟩ := Bd.kunneth (R := R) n X
  obtain ⟨u, cnt⟩ := Bd.counting b g.1 hf hT hr (isKernel κ _ _) (isKernel κ n n) (isKernel κ 1 1) ex
  refine ⟨u, fun S H χ st S' lev le ι _ la la₁ la₂ cl sum => ?_⟩
  have h : Bd.Ok H χ S' := ⟨st, lev, le⟩
  have hl : IsClassFn S' la := by
    rw [show la = ∑ i, fun x => la₁ i x * la₂ i 1 from funext fun x => by simpa using sum x 1]
    exact ⟨Finset.sum_induction _ _ (fun _ _ a b => IsLocallyConstant.add a b) (.const 0) fun i _ => (cl i).1.smooth.comp (· * la₂ i 1),
      fun x u => by simp [(cl _).1.princ], fun x u k => by simp [(cl _).1.unram x u k]⟩
  have := X.totallyComplex
  have he := isClassFn_eps lev.2 g.1
  have k := kun S S' H χ h _ _ (isKernel κ n n) (isKernel κ 1 1) ι (fun i x => eps p .univ R x⁻¹ * la₁ i x) la₂ fun i => by
    simp only [map_inv]
    exact ⟨⟨he.smooth.comp₂ (cl i).1.smooth (·⁻¹.val * ·), fun x u => by rw [he.princ, (cl i).1.princ],
      fun x u k => by rw [he.unram x u k, (cl i).1.unram x u k]⟩, (cl i).2⟩
  simp only [mul_assoc, ← Finset.mul_sum, ← sum] at k
  obtain ⟨vE, mE, bij⟩ := st.shapiro b
  obtain ⟨vM, vL⟩ := h.valid b
  have h₁ : IsHom _ (Bd.toMid b H χ S') := (h.isCocycle b).isHom vE vM
  have h₂ : IsHom 0 (Bd.toLev b H χ S') := (h.isMap b).isHom vM vL
  exact ladder h₁ h₂ h.isHom_toTens (X.valid_sys.isDifferentialGraded₂.tensor X.valid_sys.isDifferentialGraded₂) (exists_inverse (mE.isHom vE X.valid_rel) bij) (h.factor b)
    (h.zeta_eq b (isKernel κ _ _) hl) (h.commute b (isKernel κ _ _) hl) (h.htpy_kernel b (isKernel κ _ _) ex hl)
    (cnt S S' H χ h ι la la₁ la₂ hl cl sum) k

private theorem isTest_slice_and_isSchwartz {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] [T2Space Z] {U : Set (Y × Z)} (t : Kron.IsTest .univ U)
    (μ : Y → Set Z → R) (d : ∀ y, Kron.IsDist .univ (μ y)) (sm : ∀ V, Kron.IsTest .univ V → IsLocallyConstant (μ · V)) :
    (∀ y, Kron.IsTest .univ {z | (y, z) ∈ U}) ∧ Lc.IsSch .univ fun y => μ y {z | (y, z) ∈ U} := by
  have c := t.compact.image continuous_snd
  have k (y) : Kron.IsTest .univ {z | (y, z) ∈ U} :=
    ⟨c.of_isClosed_subset (t.compact.isClosed.preimage (.prodMk_right y)) fun z m => ⟨(y, z), m, rfl⟩, t.isOpen.preimage (.prodMk_right y), by simp⟩
  have lc (x) : ∀ᶠ x' in nhds x, x' ∈ U ↔ x ∈ U := by
    by_cases m : x ∈ U
    · exact (t.isOpen.eventually_mem m).mono fun _ h => iff_of_true h m
    · exact (t.compact.isClosed.isOpen_compl.eventually_mem m).mono fun _ h => iff_of_false h m
  refine ⟨k, (IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_, .intro (t.compact.image continuous_fst) fun y n => ?_, by simp⟩
  · filter_upwards [(sm _ (k y)).eventually_eq y, c.eventually_forall_of_forall_eventually (x₀ := y) (P := fun y' z => (y', z) ∈ U ↔ (y, z) ∈ U) fun z _ =>
      ((lc (y, z)).and ((((Continuous.prodMk_right y).comp continuous_snd).tendsto (y, z)).eventually (lc _))).mono fun _ h => h.1.trans h.2.symm] with y' a b
    exact .trans (congrArg _ (Set.ext fun z => ⟨fun m => (b z ⟨(y', z), m, rfl⟩).1 m, fun m => (b z ⟨(y, z), m, rfl⟩).2 m⟩)) a
  · have := d y _ _ (k y) (k y) (Set.disjoint_left.2 fun z m _ => n ⟨(y, z), m, rfl⟩)
    simpa using this

private theorem inflKer_map {R' : Type} [CommRing R'] (φ : R →+* R') {b T} (hT : Bd.IsRadTrace X b T) {c₁ : Ker n n K R} {c₂ : Ker 1 1 K R}
    (h₁ : X.IsKernel c₁) (h₂ : X.IsKernel c₂) (s) {U} (t : Kron.IsTest .univ U) :
    Bd.inflKer X b (fun s y V => φ (T s y V)) (Bd.prodKer (fun s U => φ (c₁ s U)) fun s U => φ (c₂ s U)) s U =
      φ (Bd.inflKer X b T (Bd.prodKer c₁ c₂) s U) := by
  have k (r) {U : Set (Bd.LeviMatrix₅ n K)} (t : Kron.IsTest .univ U) := isTest_slice_and_isSchwartz t (fun _ => c₂ r) (fun _ => h₂.dist r trivial) fun _ _ => .const _
  have e := Bd.Md.isClosedEmbedding_blockMat (n := n) (X := X) (b := b)
  have sc (r) : Lc.IsSch .univ (Bd.alongRad X b T r U) :=
    (isTest_slice_and_isSchwartz ⟨e.isCompact_preimage t.compact, t.isOpen.preimage e.continuous, by simp⟩ (T r) (hT.dist r) (hT.smooth r)).2
  have di (r) : Kron.IsDist .univ (Bd.prodKer c₁ c₂ r) := fun U V a b d => by
    refine .trans (congrArg (integ _) (funext fun y => ?_)) (Lc.integ_add (h₁.dist _ trivial) (k _ a).2 (k _ b).2)
    exact h₂.dist _ trivial _ _ ((k [] a).1 y) ((k [] b).1 y) (d.preimage _)
  refine .trans (Lc.integ_congr ((sc _).comp φ φ.map_zero) fun V a _ => ?_) (Lc.integ_mapₛₗ (di _) (sc _) φ.toSemilinearMap)
  exact Lc.integ_mapₛₗ (h₁.dist _ trivial) (k _ a).2 φ.toSemilinearMap

theorem boundary_map (κ : X.KroneckerData R) (nil : IsNilpotent (p : R)) (n : ℕ) (b : Bool) : ∃ c : Rˣ, (p : R) ∣ c - 1 ∧
    ∀ (R' : Type) [CommRing R'] [Algebra ℤ_[p] R'] (φ : R →ₐ[ℤ_[p]] R') (κ' : X.KroneckerData R'), (∀ N, kernel κ' N N = fun s U => φ (kernel κ N N s U)) →
      ∃ u : ℤ_[p]ˣ, ∀ S, HasBdry κ' S n b (u.val • φ c) := by
  by_cases g : n = 0; exact ⟨1, by simp, fun _ _ _ _ _ _ => ⟨1, fun _ _ _ h => (h.pos g).elim⟩⟩
  have : NeZero n := ⟨g⟩
  obtain ⟨T, hT, h, hh, ex⟩ := Bd.exists_radTrace (n := n) b κ nil
  obtain ⟨t, V, hV, ht, x, hx⟩ := hT.monic
  obtain ⟨c, hc⟩ := ((Commute.all _ x).isNilpotent_mul_right nil).isUnit_add_one
  refine ⟨c, by simp [hc], fun R' _ _ φ κ' e => ?_⟩
  have co {V : Type} (f : List V → R) (s) : cob (fun t => φ (f t)) s = φ (cob f s) := by
    induction s generalizing f with
    | nil => simp [cob]
    | cons _ _ ih => simp [cob, ih]
  have ori {N} (a a' : GA K N) : X.orientationGenerator R' a a' = φ (X.orientationGenerator R a a') := (φ.commutes _).symm
  have per : Kron.kuhn (fun s => φ (T s 1 V)) (fun I => (rad b (∑ i ∈ I, t i), 1)) = φ c := by
    rw [hc, ← hx, sub_add_cancel]; simp only [Kron.kuhn, map_sum, map_zsmul]
  have one : (p : R') ∣ φ c - 1 := by simp [hc]
  refine of_trace κ' (T := fun s y V => φ (T s y V)) ⟨by simpa using nil.map φ, g⟩
    ⟨fun s l => by ext; simp [hT.deg s l], fun s y U V a b d => by simp only [hT.dist s y U V a b d, map_add], fun s V a => (hT.smooth s V a).comp φ,
      fun s y V a => by rw [co, hT.closed s y V a, map_zero], fun s y V z a b => congrArg φ (hT.tame s y V z a b),
      fun γ a δ b s y U t => by simp only [Bd.alongRad, ori, ← map_mul]; exact congrArg φ (hT.eqv γ a δ b s y U t), t, V, hV, ht, by rwa [per]⟩
    ⟨one, t, V, hV, ht, per⟩ ⟨fun s U => φ (h s U), ⟨by ext; simp [hh.nil], fun s o U V a b d => by simp only [hh.dist s o U V a b d, map_add],
      fun s U a b d => by rw [hh.supp s U a b d, map_zero], ?_⟩, fun s U a t => ?_⟩
  · rintro _ ⟨γ, m, rfl⟩ s U a t
    simp only [ori, ← map_mul]; exact congrArg φ (hh.sym _ ⟨γ, m, rfl⟩ s U a t)
  · rw [co, ← ex s U a t]
    simp only [e, Pi.sub_apply, map_sub]
    exact congrArg _ (inflKer_map φ.toRingHom hT (isKernel κ n n) (isKernel κ 1 1) s t)

theorem boundary (κ : X.KroneckerData R) (S : Set (Pl K)) (n : ℕ) (b : Bool) : ∃ c : Rˣ, (∃ m : ℤ, (p : R) ∣ c - m) ∧ HasBdry κ S n b c := by
  by_cases g : IsNilpotent (p : R)
  swap; exact ⟨1, ⟨1, by simp⟩, fun H χ h => (g h.nil).elim⟩
  obtain ⟨c, ⟨x, hx⟩, k⟩ := boundary_map κ g n b
  obtain ⟨u, k⟩ := k R (.id _ _) κ fun _ => rfl
  obtain ⟨y, hy⟩ := map_dvd (algebraMap ℤ_[p] R) (Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 u.val))
  refine ⟨Units.map (algebraMap ℤ_[p] R) u * c, ⟨u.val.appr 1, algebraMap _ _ u.val * x + y, ?_⟩, by simpa [Algebra.smul_def] using k S⟩
  simp at hy ⊢
  linear_combination algebraMap _ R u.val * hx + hy

end ArtinAllFields.Zeta
