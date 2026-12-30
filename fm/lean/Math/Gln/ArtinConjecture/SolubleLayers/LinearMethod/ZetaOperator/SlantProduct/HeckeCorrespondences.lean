import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.SlantProduct.CapProduct

noncomputable section
open Matrix Function
namespace ArtinSoluble.L.Op.Slant
open Z.K
open ArtinGalois.Z (FiniteAdelicGeneralLinear₂ iK)
variable {K : Type} [Field K] [NumberField K] {N r : ℕ} {R δ δ' δ'' A B I I' : Type} [CommRing R] [AddCommGroup A] [AddCommGroup B]
  [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ'] [Fintype δ''] [DecidableEq δ'']
  {L : Level K N R δ} {L' : Level K N R δ'} {L'' : Level K N R δ''} {f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N} {k : Ker K N R δ δ'} {η : AdelicCochain K N R δ'}
  {U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {C : Set (FiniteAdelicGeneralLinear₂ K N)}

theorem exists_finset (hU : IsNeat U) (hC : IsCompact C) : ∃ S : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U), ∀ {A : Type} [AddCommGroup A] (F : FiniteAdelicGeneralLinear₂ K N ⧸ U → A),
    (∀ x, x.out ∉ C → F x = 0) → ∑ᶠ x, F x = ∑ x ∈ S, F x :=
  have := QuotientGroup.discreteTopology hU.isOpen
  ⟨(hC.image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete.toFinset, fun F h =>
    finsum_eq_sum_of_support_subset F fun x hx => (Set.Finite.mem_toFinset _).2 ⟨_, not_not.1 (mt (h x) hx), x.out_eq⟩⟩

theorem exists_finset' (hU : IsNeat U) {h : FiniteAdelicGeneralLinear₂ K N → B} (hC : HasCompactSupport h) : ∃ S : Finset (FiniteAdelicGeneralLinear₂ K N ⧸ U),
    ∀ {A : Type} [AddCommGroup A] (F : FiniteAdelicGeneralLinear₂ K N ⧸ U → A), (∀ x, h x.out = 0 → F x = 0) → ∑ᶠ x, F x = ∑ x ∈ S, F x :=
  (exists_finset hU hC).imp fun _ e _ _ F z => e F fun x m => z x (image_eq_zero_of_notMem_tsupport m)

theorem finsum_shift (F : FiniteAdelicGeneralLinear₂ K N → A) (h : ∀ x (u : U), F (x * u) = F x) (a) : ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, F (a * x.out) = ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, F x.out :=
  finsum_eq_of_bijective _ (MulAction.bijective a) fun x => by
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul U (a • x.out)
    rw [← MulAction.Quotient.mk_smul_out, e, h]; rfl

theorem cor_eqv {h} (hh : IsCor L L' h) (u : L.U) (u' : L'.U) (a b : FiniteAdelicGeneralLinear₂ K N) : L'.σ u' * h ((a * u)⁻¹ * (b * u')) = h (a⁻¹ * b) * L.σ u := by
  rw [← hh.eqv u⁻¹ u' (a⁻¹ * b), Matrix.mul_assoc _ (L.σ _), ← map_mul]; simp [mul_assoc]

theorem cor_left {h} (hh : IsCor L L' h) (u : L.U) (a b : FiniteAdelicGeneralLinear₂ K N) : h ((a * u)⁻¹ * b) = h (a⁻¹ * b) * L.σ u := by simpa using cor_eqv hh u 1 a b

theorem hecke_eq {h} (hh : IsCor L L' h) (hη : L'.IsCo η) (s a) : hecke L'.U h η s a = ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ L'.U, η s x.out ᵥ* h (a⁻¹ * x.out) := by
  simpa only [inv_mul_cancel_left, hecke] using finsum_shift (U := L'.U) (fun x => η s x ᵥ* h (a⁻¹ * x)) (fun x u => by
    rw [hη.right, vecMul_vecMul]; exact congrArg _ (by simpa using cor_eqv hh 1 u a x)) a

theorem isCo_hecke {h} (hh : IsCor L L' h) (hη : L'.IsCo η) : L.IsCo (hecke L'.U h η) where
  nil := funext fun _ => by simp [hecke, hη.nil]
  left γ s a := by simp only [hecke, mul_assoc, hη.left]
  right u s a := by
    obtain ⟨S, e⟩ := exists_finset' L'.neat (hh.compact.comp_homeomorph (.mulLeft a⁻¹))
    simp only [hecke_eq hh hη, cor_left hh]
    rw [e _ (by simp +contextual), e _ (by simp +contextual), sum_vecMul]; simp

theorem cob_hecke {h} (hh : IsCor L L' h) (η : AdelicCochain K N R δ') : cob (hecke L'.U h η) = hecke L'.U h (cob η) := by
  obtain ⟨S, e⟩ := exists_finset' L'.neat hh.compact
  funext s a
  simp only [cob_apply, hecke, fun v : _ → δ' → R => e (fun x => v x ᵥ* h x.out) (by simp +contextual), cob_sum, cob_vec]

theorem hecke_cap {h} (hh : IsCor L'' L h) (f : Chain K N) (k : Ker K N R δ δ') (η : AdelicCochain K N R δ') :
    hecke L.U h (cap f k η) = cap f (fun t a a' => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ L.U, k t (a * x.out) a' * h x.out) η := by
  obtain ⟨S, e⟩ := exists_finset' L.neat hh.compact
  funext s a
  rw [hecke, e _ (by simp +contextual)]
  simp only [cap, vecMul_eilenbergZilber, fun v : _ → Matrix δ' δ R => e (fun x => v x * h x.out) (by simp +contextual), integ, Finsupp.sum, smul_vecMul, sum_vecMul,
    vecMul_sum, eilenbergZilber_sum, ez_vecMul, vecMul_vecMul, Finset.smul_sum]
  exact Finset.sum_comm

structure Adm (U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (C : Set (FiniteAdelicGeneralLinear₂ K N)) (c : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A) : Prop where
  rel : ∀ t, ¬ Spans t → ∀ a a', c t a a' = 0
  inv : ∀ γ t a a' (u : U) (u' : U'), c (t.map (γ * ·)) (iK K N γ * a * u) (iK K N γ * a' * u') = c t a a'
  supp : ∀ t a a', a⁻¹ * a' ∉ C → c t a a' = 0

def diff (f : Subgroup (FiniteAdelicGeneralLinear₂ K N) → Chain K N) (U U' : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (c : List (GL (Fin N) K) → FiniteAdelicGeneralLinear₂ K N → FiniteAdelicGeneralLinear₂ K N → A) : A :=
  (integ (f U) fun t a => ∑ᶠ a' : FiniteAdelicGeneralLinear₂ K N ⧸ U', c t a a'.out) - integ (f U') fun t a' => ∑ᶠ a : FiniteAdelicGeneralLinear₂ K N ⧸ U, c t a.out a'

theorem map_diff (hU : IsNeat U) (hU' : IsNeat U') (hC : IsCompact C) {c} (h : Adm U U' C c) (g : A →+ B) :
    g (diff f U U' c) = diff f U U' fun t a a' => g (c t a a') := by
  have key : ∀ {U C} {F : FiniteAdelicGeneralLinear₂ K N ⧸ U → A}, IsNeat U → IsCompact C → (∀ x : FiniteAdelicGeneralLinear₂ K N ⧸ U, x.out ∉ C → F x = 0) → g (∑ᶠ x, F x) = ∑ᶠ x, g (F x) :=
    fun a b z => by
      obtain ⟨S, e⟩ := exists_finset a b
      rw [e _ z, e _ fun x m => by rw [z x m, map_zero], map_sum]
  rw [diff, map_sub, map_integ, map_integ]
  exact congrArg₂ (integ _ · - integ _ ·)
    (funext₂ fun t a => key hU' ((Homeomorph.mulLeft a⁻¹).isCompact_preimage.2 hC) fun x => h.supp t a x.out)
    (funext₂ fun t a => key hU (((Homeomorph.inv _).trans (.mulRight a)).isCompact_preimage.2 hC) fun x => h.supp t x.out a)

variable (A) in
theorem exists_bound (hf : IsFund f) (hU : IsNeat U) (hU' : IsNeat U') (hC : IsCompact C) : ∃ w : List (GL (Fin N) K) × FiniteAdelicGeneralLinear₂ K N × FiniteAdelicGeneralLinear₂ K N →₀ ℤ,
    ∀ c, Adm (A := A) U U' C c → diff f U U' c = ∑ x ∈ w.support, w x • cob (c · x.2.1 x.2.2) x.1 := by
  let c₀ t a a' (c : {c // Adm (A := A) U U' C c}) := c.1 t a a'
  have h : Adm U U' C c₀ := ⟨fun t h a a' => funext (·.2.rel t h a a'), fun γ t a a' u u' => funext (·.2.inv γ t a a' u u'),
    fun t a a' h => funext (·.2.supp t a a' h)⟩
  let W := Submodule.span ℤ (Set.range fun x : _ × _ × _ => cob (c₀ · x.2.1 x.2.2) x.1)
  obtain ⟨B, _, g, hg⟩ : ∃ (B : Type) (_ : AddCommGroup B) (g : _ →+ B), ∀ x, g x = 0 ↔ x ∈ W :=
    ⟨_, _, W.mkQ.toAddMonoidHom, fun _ => Submodule.Quotient.mk_eq_zero W⟩
  have := hf.fubini U U' hU hU' B (fun t a a' => g (c₀ t a a'))
    (funext₃ fun t a a' => by rw [cob_apply, cob_apply, ← map_cob]; exact (hg _).2 (Submodule.subset_span ⟨(t, a, a'), rfl⟩))
    (fun t n => funext₂ fun a a' => by rw [h.rel t n, map_zero]; rfl) (fun γ t a a' u m u' m' => congrArg g (h.inv γ t a a' ⟨u, m⟩ ⟨u', m'⟩))
    ⟨C, hC, fun t a a' => not_imp_comm.1 fun n => by rw [h.supp t a a' n, map_zero]⟩
  obtain ⟨w, e⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((hg _).1 ((map_diff (f := f) hU hU' hC h g).trans (sub_eq_zero.2 this)))
  refine ⟨w, fun c hc => (map_diff hU hU' hC h (Pi.evalAddMonoidHom _ ⟨c, hc⟩)).symm.trans ?_⟩
  simp only [← e, Finsupp.sum, map_sum, map_zsmul, map_cob]; rfl

theorem cap_hecke {h} (hh : IsCor L' L'' h) (hk : IsKer L L' r k) (closed : cob k = 0) (hf : IsFund f) :
    NullHtpy L L'' fun η => cap (f L'.U) k (hecke L''.U h η) -
      cap (f L''.U) (fun t a a'' => ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ L'.U, h x.out⁻¹ * k t a (a'' * x.out)) η := by
  have k0 : k [] = 0 := by simpa [cob_cons] using congrFun closed [1]
  obtain ⟨w, hw⟩ := exists_bound (δ → R) hf L'.neat L''.neat hh.compact
  refine null_congr (sum_mem (t := w.support) fun x _ => zsmul_mem (atom hk k0 (h (x.2.1⁻¹ * x.2.2)) x.1 x.2.1 x.2.2) (w x)) fun η hη s a => ?_
  have e := hw (fun t a' a'' => q (s.length - 1) k (η · a'' ᵥ* h (a'⁻¹ * a'')) s t a a') ⟨fun t n _ _ => q_rel hk n ..,
    fun γ t a' a'' u u' => q_inv hk γ u (fun t => by rw [hη.right, hη.left, vecMul_vecMul, cor_eqv hh]; simp [mul_assoc]) ..,
    fun t a' a'' n => by simp [q, image_eq_zero_of_notMem_tsupport n]⟩
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, closed, q_zero, sub_zero, smul_comm (w _), ← Finset.smul_sum, cap_eq, ← smul_sub]
  refine congrArg _ (.trans (congrArg₂ (integ _ · - integ _ ·) (funext₂ fun t b => ?_) (funext₂ fun t b => ?_)) e)
  · obtain ⟨S, e⟩ := exists_finset' L''.neat (hh.compact.comp_homeomorph (.mulLeft b⁻¹))
    simp only [q, hecke_eq hh hη]
    rw [e _ (by simp +contextual), e _ (by simp +contextual), sum_vecMul]
  · obtain ⟨S, e⟩ := exists_finset' L'.neat (hh.compact.comp_homeomorph ((Homeomorph.inv _).trans (.mulRight b)))
    have sh : ∀ t, ∑ᶠ x : FiniteAdelicGeneralLinear₂ K N ⧸ L'.U, h x.out⁻¹ * k t a (b * x.out) = ∑ x ∈ S, h (x.out⁻¹ * b) * k t a x.out := fun t => by
      simpa using (finsum_shift (U := L'.U) (fun x => h (x⁻¹ * b) * k t a x) (fun x u => by
        rw [cor_left hh, Matrix.mul_assoc]; exact congrArg _ (by simpa using hk.right 1 u t a x)) b).trans (e _ (by simp +contextual))
    refine .trans ?_ (e _ (by simp +contextual [q])).symm
    simp only [q, vecMul_eilenbergZilber]
    simp only [sh, vecMul_sum, eilenbergZilber_sum, vecMul_vecMul]

end ArtinSoluble.L.Op.Slant
