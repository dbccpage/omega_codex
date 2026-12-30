import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.LefschetzFormula

open NumberField Filter Finset GaussianVarieties GaussianVarieties.Weil GaussianVarieties.Weil.Super Module Setting Ground
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.VarietiesAutomorphy

theorem symmDiff_singleton {α : Type} {a : α} {U : Finset α} (n : a ∉ U) : symmDiff {a} U = insert a U := by ext; grind [mem_symmDiff]

variable [Ground] {K : Type} [Field K] [NumberField K]

theorem mv_mul (y z : Z) (τ : K →+* Qbar) : mv (y * z) τ = mv y (mv z τ) := RingHom.ext fun a => by simp [mv]
theorem mv_one (τ : K →+* Qbar) : mv 1 τ = τ := RingHom.ext fun a => by simp [mv]
theorem mv_injective (z : Z) : Function.Injective (mv (K := K) z) := fun a b h => by rw [← mv_one a, ← mv_one b, ← inv_mul_cancel z, mv_mul, mv_mul, h]
theorem mv_pow {z : Z} {τ : K →+* Qbar} (h : mv z τ = τ) (n : ℕ) : mv (z ^ n) τ = τ := by
  induction n with
  | zero => rw [pow_zero, mv_one]
  | succ n k => rw [pow_succ, mv_mul, h, k]

theorem At.anti {s s' : Finset Qbar} {x O r} (h : At s x O r) (l : s' ⊆ s) : At s' x O r := ⟨h.acts, h.red, h.ker, fun a m => h.raise a (l m)⟩

theorem frequently_split (h : St_split) : ∃ᶠ x in Ground.frobenius, ∀ τ : K →+* Qbar, mv x.2 τ = τ := by
  let b := finBasis ℚ K
  refine (h (univ.image fun y : (K →+* Qbar) × _ => y.1 (b y.2))).mono fun x h τ => RingHom.ext fun a => ?_
  exact LinearMap.congr_fun (b.ext (f₁ := (mv x.2 τ).toRatAlgHom.toLinearMap) (f₂ := τ.toRatAlgHom.toLinearMap) fun k => h _ (mem_image_of_mem _ (mem_univ (τ, k)))) a

theorem s_comp : St_comp := fun lef model swap count sel split meet fix part K _ _ i d c S sm => by
  obtain ⟨P, W, C, rfl, mo⟩ := model K d c S sm
  have hom : ∀ f ∈ S, ∃ n, f.IsHomogeneous n := fun f m => (sm.homogeneous _ ⟨f, m, rfl⟩).imp fun _ e => e.of_map (FaithfulSMul.algebraMap_injective ..)
  obtain ⟨Φ, Φ1, hΦ⟩ := lef P
  obtain ⟨s0, sw⟩ := swap K _ S P W C mo
  obtain ⟨D, hD⟩ : ∃ D : Finset (K →+* Qbar) → End ℂ (Coh P), ∀ U, Φ (swapAt W C U) = 1 - D U := ⟨fun U => 1 - Φ (swapAt W C U), by simp⟩
  have D0 : D ∅ = 0 := by simpa [s0, Φ1] using (hD ∅).symm
  have Dm (U U') : D U * D U' = D U + D U' - D (symmDiff U U') := by
    have := (hΦ _ (sw U').1).1 _ (sw U).1 ((sw U').2.1 U ▸ (sw _).1)
    rw [(sw U').2.1, hD, hD, hD, symmDiff_comm] at this
    rw [← sub_sub_cancel 1 (D (symmDiff U U')), this]; noncomm_ring
  have Dd (U j) : ∀ y ∈ dg P j, D U y ∈ dg P j := fun y m => by simpa [hD] using sub_mem m ((hΦ _ (sw U).1).2.1 j y m)
  have Dz (U z) : ac P z * D U = D (U.image (mv z)) * ac P z := by
    have := (hΦ _ (sw U).1).2.2.1 z
    rw [(sw U).2.2, hD, hD, mul_sub, sub_mul, mul_one, one_mul, sub_right_inj] at this
    exact this
  obtain ⟨e, he⟩ : ∃ e : (K →+* Qbar) → End ℂ (Coh P), ∀ τ, D {τ} = (2 : ℂ) • e τ := ⟨fun τ => (2 : ℂ)⁻¹ • D {τ}, by simp⟩
  have inj {a : ℂ} (h : a ≠ 0) := smul_right_injective (End ℂ (Coh P)) h
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  have e4 (τ τ') : (4 : ℂ) • (e τ * e τ') = D {τ} + D {τ'} - D (symmDiff {τ} {τ'}) := by rw [← Dm, he, he, smul_mul_smul_comm]; norm_num
  have ee (τ) : e τ * e τ = e τ := inj h4 <| (e4 τ τ).trans (by rw [symmDiff_self, bot_eq_empty, D0, he, sub_zero, ← add_smul]; norm_num)
  have ec (τ τ') : Commute (e τ) (e τ') := inj h4 <| (e4 τ τ').trans (.trans (by rw [symmDiff_comm, add_comm]) (e4 τ' τ).symm)
  have ed (τ j) : ∀ y ∈ dg P j, e τ y ∈ dg P j := fun y m => by simpa [he] using Submodule.smul_mem _ (2 : ℂ)⁻¹ (Dd {τ} j y m)
  have ez (τ z) : ac P z * e τ = e (mv z τ) * ac P z := inj two_ne_zero <| by simpa only [image_singleton, he, mul_smul_comm, smul_mul_assoc] using Dz {τ} z
  have ez' {τ z} (h : mv z τ = τ) : Commute (e τ) (ac P z) := ((ez τ z).trans (by rw [h])).symm
  obtain ⟨s, hs⟩ := fix K _ S P W C hom mo
  choose t ht using fun U => meet P _ (sw U).1
  have key : ∀ᶠ x in Ground.frobenius, modulus x.2 = x.1.1.1 ∧ ∃ φ : (K →+* Qbar) → 𝓞 K →+* ZModAlgebraicClosure x.1.1,
      (∀ w, Over i x.1 w → ∀ k : ℕ, RingHom.ker (φ (mv (x.2 ^ k) i)) = w.asIdeal ∧ (mv (x.2 ^ k) i = i ↔ LanglandsGroupTheory.primeDegree w ∣ k)) ∧
      ∀ U : Finset (K →+* Qbar), U.image (mv x.2) = U → ∀ n > 0, (∀ τ ∈ U, mv (x.2 ^ n) τ = τ) → H.str (D U * ac P (x.2 ^ n)) = 2 * ∑ τ ∈ U, (fixedSolutionCount S (φ τ) (x.1.1.1 ^ n) : ℂ) := by
    filter_upwards [eventually_modulus 0, sel K i (s ∪ univ.biUnion t), eventually_all.2 fun U => (hΦ _ (sw U).1).2.2.2] with x md ⟨O, r, a, φ, hφ, ov⟩ lf
    refine ⟨md.1, φ, ov, fun U fx n n0 all => ?_⟩
    have (U : Finset (K →+* Qbar)) (fx : U.image (mv x.2) = U) : H.str ((1 - D U) * ac P (x.2 ^ n)) = 2 * ∑ τ with τ ∉ U ∧ mv (x.2 ^ n) τ = τ, (fixedSolutionCount S (φ τ) (x.1.1.1 ^ n) : ℂ) := by
      have fx : (swapAt W C U).map (gal x.2) = swapAt W C U := ((sw U).2.2 _).trans (congrArg _ fx)
      obtain ⟨B, m, b⟩ := ht U x O r (a.anti ((subset_biUnion_of_mem t (mem_univ U)).trans subset_union_right)) fx
      rw [← hD, ← lf U fx B m n n0, hs x O r φ (a.anti subset_union_left) hφ U B b n n0]; push_cast; rfl
    have u := this U fx
    have v := this ∅ (image_empty _)
    rw [D0, sub_zero, ← sum_filter_add_sum_filter_not _ (· ∈ U), filter_filter, filter_filter] at v
    rw [sub_mul, map_sub, v] at u
    rw [← sub_sub_cancel _ (H.str _), u, mul_add, sub_eq_iff_eq_add]
    congr 3 <;> ext τ <;> simp [and_comm]
    exact all τ
  have orth (τ τ') (n : τ ≠ τ') : e τ * e τ' = 0 := by
    obtain ⟨x, fx, md, φ, -, h⟩ := ((frequently_split (K := K) split).and_eventually key).exists
    refine (part P (e τ * e τ') x.2 (by rw [mul_assoc, ← mul_assoc (e τ'), ← (ec τ τ').eq, mul_assoc, ee, ← mul_assoc, ee]) (fun j y m => ed τ _ _ (ed τ' _ _ m)) ((ez' (fx τ)).mul_left (ez' (fx τ')))).2.2
      (by rw [md]; exact_mod_cast x.1.1.2.one_lt) fun k k0 => mul_left_cancel₀ h4 ?_
    replace h (U) := h U (by rw [funext fx, image_id']) k k0 fun τ _ => mv_pow (fx τ) k
    rw [← smul_eq_mul, ← map_smul, ← smul_mul_assoc, e4, sub_mul, add_mul, map_sub, map_add, h, h, h, symmDiff_singleton (mt mem_singleton.1 n), sum_pair n]
    simp [mul_add]
  have sum (U) : D U = (2 : ℂ) • ∑ τ ∈ U, e τ := by
    induction U using Finset.induction with
    | empty => simp [D0]
    | insert τ U n k =>
      have := Dm {τ} U
      rw [symmDiff_singleton n, k, he, smul_mul_smul_comm, mul_sum, sum_eq_zero fun σ m => orth τ σ (by rintro rfl; exact n m), smul_zero, eq_comm, sub_eq_zero] at this
      rw [← this, sum_insert n, smul_add]
  refine ⟨P, fun j => dg P j ⊓ LinearMap.range (e i), fun j => ⟨inf_le_left, fun z h y ⟨m, v, k⟩ => ⟨ac_mem z j y m, ac P z v, by rw [← k]; exact LinearMap.congr_fun (ez' h).eq v⟩⟩,
    key.mono fun x ⟨md, φ, ov, h⟩ w o => ?_⟩
  have fx := (ov w o _).2.2 dvd_rfl
  have nm : Ideal.absNorm w.asIdeal = x.1.1.1 ^ LanglandsGroupTheory.primeDegree w := LanglandsGroupTheory.pnorm_eq_pow o.mem
  obtain ⟨a, b, -⟩ := part P (e i) _ (ee i) (ed i) (ez' fx)
  refine ⟨fx, fun j y m => (a j y m).trans (by rw [map_pow, md, nm, Nat.cast_pow]), fun E _ _ φ' m k card => ?_⟩
  have m0 : 0 < m := Nat.pos_of_ne_zero fun z => (Finite.one_lt_card (α := E)).ne' (by rw [card, z, pow_zero])
  rw [← b, ← pow_mul]
  rw [nm, ← pow_mul] at card
  replace fx := pow_mul x.2 _ m ▸ mv_pow fx m
  generalize hn : LanglandsGroupTheory.primeDegree w * m = n at *
  let U : Finset (K →+* Qbar) := {τ | ∃ k : ℕ, mv (x.2 ^ k) i = τ}
  have mem {τ} : τ ∈ U ↔ ∃ k : ℕ, mv (x.2 ^ k) i = τ := by simp [U]
  have := h U (eq_of_subset_of_card_le (image_subset_iff.2 fun τ m => have ⟨k, e⟩ := mem.1 m; mem.2 ⟨k + 1, by rw [pow_succ', mv_mul, e]⟩) (card_image_of_injective _ (mv_injective _)).ge)
    n (hn ▸ mul_pos (LanglandsGroupTheory.primeDegree_pos w) m0) fun τ m => have ⟨k, e⟩ := mem.1 m; by rw [← e, ← mv_mul, pow_mul_comm, mv_mul, fx]
  rw [sum, smul_mul_assoc, map_smul, sum_mul, map_sum, smul_eq_mul, mul_right_inj' two_ne_zero, sum_congr rfl (g := fun _ => H.str (e i * ac P (x.2 ^ n))),
    sum_congr rfl (f := fun τ => (fixedSolutionCount S (φ τ) (x.1.1.1 ^ n) : ℂ)) (g := fun _ => ((solutions S φ').ncard : ℂ)), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_right_inj' (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨i, mem.2 ⟨0, by rw [pow_zero, mv_one]⟩⟩))] at this
  · exact this.symm
  · intro τ m
    obtain ⟨l, rfl⟩ := mem.1 m
    rw [← card, (count K _ S).1 hom _ E _ φ' ((ov w o l).1.trans k.symm)]
  · intro τ m
    obtain ⟨l, rfl⟩ := mem.1 m
    rw [← mul_inv_cancel_left (x.2 ^ l) (x.2 ^ n), ac_mul, ← mul_assoc, ← ez, mul_assoc, str_conj, mul_assoc, ← ac_mul, ← ac_mul, mul_inv_cancel_left, mul_assoc, pow_mul_comm, inv_mul_cancel_left]

end GeneralLinearForms.Link.VarietiesAutomorphy
