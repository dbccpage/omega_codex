import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.DicksonUnipotent
import Gln.Functoriality.SmallRank.GaloisRepresentations.SerreConjecture.TeichmullerLift
import Gln.Functoriality.SmallRank.Statements.SerreFontaineMazur.SerreWeakForm
section
set_option linter.unusedSectionVars false
open scoped Classical OnePoint Matrix
open OnePoint Finset
noncomputable section
namespace TotallyRealModularity.DicksonIrreducibleSubgroup₂.DicksonSubgroupLemmas
open TotallyRealModularity.D.k TotallyRealModularity.D.h
variable {k : Type} [Field k]
def conjSub (H : Subgroup (GL (Fin 2) k)) (Y : GL (Fin 2) k) : Subgroup (GL (Fin 2) k) :=
  H.comap (MulAut.conj Y).toMonoidHom
theorem mem_conjSub {H : Subgroup (GL (Fin 2) k)} {Y s : GL (Fin 2) k} : s ∈ conjSub H Y ↔ Y * s * Y⁻¹ ∈ H := Iff.rfl
theorem conjSub_fin {H : Subgroup (GL (Fin 2) k)} [Finite H] (Y : GL (Fin 2) k) : Finite (conjSub H Y) :=
  Finite.of_injective (fun s : conjSub H Y => (⟨Y * s * Y⁻¹, s.2⟩ : H)) fun a b e =>
    Subtype.ext (by simpa using congrArg Subtype.val e)
theorem exists_mem_conjSub_val_eq_conj {H : Subgroup (GL (Fin 2) k)} {Y : GL (Fin 2) k} {P Q : Matrix (Fin 2) (Fin 2) k} (hP : Y.val = P)
    (hQ : (Y⁻¹).val = Q) {a b c d : k} (h : MatrixEntriesMem H a b c d) : ∃ s ∈ conjSub H Y, s.val = Q * !![a, b; c, d] * P := by
  obtain ⟨g, hg, e⟩ := h
  exact ⟨Y⁻¹ * g * Y, by rw [mem_conjSub]; convert hg using 1; group, by rw [Units.val_mul, Units.val_mul, hQ, hP, e]⟩
theorem Mm_of_exists_mem_val_eq {H : Subgroup (GL (Fin 2) k)} {M : Matrix (Fin 2) (Fin 2) k} {a b c d : k} (h : ∃ s ∈ H, s.val = M)
    (e : M = !![a, b; c, d]) : MatrixEntriesMem H a b c d := by
  obtain ⟨s, hs, h⟩ := h; exact ⟨s, hs, h.trans e⟩
theorem one_of_pow {p : ℕ} [CharP k p] (hp : p.Prime) {x : k} (n : ℕ) (h : x ^ p ^ n = 1) : x = 1 := by
  have := Fact.mk hp
  have e : (x - 1) ^ p ^ n = 0 := by rw [sub_pow_char_pow, h, one_pow, sub_self]
  exact sub_eq_zero.1 ((pow_eq_zero_iff (pow_ne_zero n hp.ne_zero)).1 e)

theorem eq_translation_of_pow_char_eq_one {p : ℕ} [CharP k p] (hp : p.Prime) {g : GL (Fin 2) k} (c0 : g.val 1 0 = 0) (hg : g ^ p = 1) (g1 : g ≠ 1) :
    g.val = !![1, g.val 0 1; 0, 1] ∧ g.val 0 1 ≠ 0 := by
  have pw : ∀ m : ℕ, (g ^ m).val 1 0 = 0 ∧ (g ^ m).val 0 0 = g.val 0 0 ^ m ∧ (g ^ m).val 1 1 = g.val 1 1 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      refine ⟨?_, ?_, ?_⟩ <;> rw [pow_succ, Units.val_mul] <;>
        simp only [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2.1, ih.2.2, c0] <;> ring
  have a1 := one_of_pow hp 1 (by rw [pow_one, ← (pw p).2.1, hg]; simp)
  have d1 := one_of_pow hp 1 (by rw [pow_one, ← (pw p).2.2, hg]; simp)
  have ev : g.val = !![1, g.val 0 1; 0, 1] := (Matrix.eta_fin_two g.val).trans (by rw [a1, d1, c0])
  refine ⟨ev, fun b0 => g1 (Units.ext ?_)⟩
  rw [ev, b0, Units.val_one, Matrix.one_fin_two]
theorem exists_translation_mem_of_projective {p : ℕ} [CharP k p] (hp : p.Prime) {H : Subgroup (GL (Fin 2) k)} [Finite H] {g : GL (Fin 2) k}
    (hg : g ∈ H) {t : k} (ht : IsTranslationBy (ph k g) t) : ∃ n : ℕ, ¬ p ∣ n ∧ MatrixEntriesMem H 1 (n * t) 0 1 := by
  have c0 : g 1 0 = 0 := smul_infty_eq_self_iff.1 ht.1
  have d0 := d_ne g c0
  have e0 : g • ((0 : k) : OnePoint k) = _ := ht.2 0
  have e1 : g • ((1 : k) : OnePoint k) = _ := ht.2 1
  rw [smul_some_eq_ite] at e0 e1
  simp only [c0, zero_add, d0, if_false, coe_eq_coe, mul_zero, mul_one, div_eq_iff d0] at e0 e1
  have ev : g.val = !![g 1 1, t * g 1 1; 0, g 1 1] := (Matrix.eta_fin_two g.val).trans (by
    rw [c0, e0, show g.val 0 0 = g 1 1 by linear_combination e1 - e0])
  have pw : ∀ m : ℕ, (g ^ m).val = !![g 1 1 ^ m, m * t * g 1 1 ^ m; 0, g 1 1 ^ m] := fun m => by
    induction m with
    | zero => simp [Matrix.one_fin_two]
    | succ m ih =>
      rw [pow_succ, Units.val_mul, ih, ev, Matrix.mul_fin_two]
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
  let x : H := ⟨g, hg⟩
  have hN := orderOf_pos x
  have gN : g ^ orderOf x = 1 := by simpa [x] using congrArg Subtype.val (pow_orderOf_eq_one x)
  obtain ⟨e, r, hr, hNe⟩ := Nat.exists_eq_pow_mul_and_not_dvd hN.ne' p hp.ne_one
  have aN : g 1 1 ^ orderOf x = 1 := by
    have := congrArg (fun M : GL (Fin 2) k => M.val 0 0) gN
    simp [pw] at this; exact this
  have ar : g 1 1 ^ r = 1 := one_of_pow hp e (by rw [← pow_mul, mul_comm, ← hNe, aN])
  exact ⟨r, hr, Mm_of_exists_mem_val_eq ⟨g ^ r, pow_mem hg r, pw r⟩ (by rw [ar]; simp)⟩

theorem transl {p : ℕ} [IsAlgClosed k] [CharP k p] (hp : p.Prime) (h5 : 5 ≤ p) {H : Subgroup (GL (Fin 2) k)}
    [Fintype (H.map (ph k))] {u : GL (Fin 2) k} (hu : u ∈ H) {s : k} (s0 : s ≠ 0) (tu : IsTranslationBy (ph k u) s)
    (o0 : ((0 : k) : OnePoint k) ∈ OrbitFinset (H.map (ph k)) (∞ : OnePoint k)) (t : k)
    (ht : (t : OnePoint k) ∈ OrbitFinset (H.map (ph k)) (∞ : OnePoint k)) : ∃ g ∈ H, IsTranslationBy (ph k g) t := by
  have hn : ∀ n : ℕ, 0 < n → n < 5 → (n : k) ≠ 0 := fun n a b e => by
    have := Nat.le_of_dvd a ((CharP.cast_eq_zero_iff k p n).1 e); omega
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast hn 2 (by omega) (by omega)
  have hT2 : Two (H.map (ph k)) (OnePoint k) := by
    rintro ⟨_, g, hg, rfl⟩ h1
    exact two_gl h2 g fun e => h1 (Subtype.ext (Equiv.ext e))
  set O := OrbitFinset (H.map (ph k)) (∞ : OnePoint k)
  have b0 : 0 < cb (H.map (ph k)) (∞ : OnePoint k) := card_pos.2 ⟨⟨ph k u, u, hu, rfl⟩, by
    have n1 : ph k u ≠ 1 := fun e => s0 (by have := tu.2 0; rw [e] at this; simpa [eq_comm] using this)
    simp only [mem_filter]
    exact ⟨mem_univ _, fun e => n1 (congrArg Subtype.val e), ((mem_translationSubgroup_iff u).1 ⟨s, tu⟩).resolve_left n1⟩⟩
  have b3 : 3 ≤ cb (H.map (ph k)) (∞ : OnePoint k) := by
    obtain ⟨j, hj⟩ := exists_cb_add_one_eq_pow_gl_two hp H ∞
    rcases j with _ | j
    · rw [pow_zero] at hj; omega
    · have : p ≤ p ^ (j + 1) := Nat.le_self_pow (by omega) p
      omega
  have hc := wild hT2 ∞ b3 (one_lt_card.2 ⟨_, o0, _, self_mem_orbitFinset _, coe_ne_infty _⟩)
  have e : (univ.filter fun g : H.map (ph k) => g.1 ∈ TranslationSubgroup k) = insert 1 (univ.filter fun g : H.map (ph k) =>
      g ≠ 1 ∧ g • (∞ : OnePoint k) = ∞ ∧ ∀ z : OnePoint k, g • z = z → z = ∞) := by
    ext ⟨_, g, hg, rfl⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_translationSubgroup_iff, Subtype.ext_iff, ne_eq]
    exact ⟨fun h => (em _).imp_right fun n => ⟨n, h.resolve_left n⟩, Or.imp_right And.right⟩
  have e2 : (univ.filter fun g : H.map (ph k) => g.1 ∈ TranslationSubgroup k).image (· • ((0 : k) : OnePoint k)) = O.erase ∞ := by
    refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
    · obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hz
      obtain ⟨s, hs⟩ := (mem_filter.1 hσ).2
      exact mem_erase.2 ⟨show σ.1 _ ≠ _ by rw [hs.2]; exact coe_ne_infty _, invariant_orbitFinset _ σ _ o0⟩
    · rw [card_image_of_injOn, e, card_insert_of_notMem (by simp), card_erase_of_mem (self_mem_orbitFinset _), hc]
      · exact Nat.succ_le_succ (le_of_eq (by unfold cb; congr))
      intro σ hσ τ hτ est
      obtain ⟨s, hs⟩ := (mem_filter.1 hσ).2
      obtain ⟨r, hr⟩ := (mem_filter.1 hτ).2
      have : s = r := by simpa using (hs.2 0).symm.trans (est.trans (hr.2 0))
      refine Subtype.ext (Equiv.ext fun z => ?_)
      induction z using OnePoint.rec <;> simp [hs.1, hs.2, hr.1, hr.2, this]
  obtain ⟨σ, hσ, e3⟩ := mem_image.1 (e2 ▸ mem_erase.2 ⟨coe_ne_infty t, ht⟩)
  obtain ⟨s, hs⟩ := (mem_filter.1 hσ).2
  have : s = t := by simpa using (hs.2 0).symm.trans e3
  obtain ⟨g, hg, eg⟩ := Subgroup.mem_map.1 σ.2
  exact ⟨g, hg, by rw [eg, ← this]; exact hs⟩
theorem irr_tri {H : Subgroup (GL (Fin 2) k)}
    (hI : ∀ V : Submodule k (Fin 2 → k), (∀ h ∈ H, ∀ v ∈ V, h.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) (Y : GL (Fin 2) k) :
    ∃ h ∈ conjSub H Y, h.val 1 0 ≠ 0 := by
  by_contra hn
  push Not at hn
  let V : Submodule k (Fin 2 → k) := LinearMap.ker ((LinearMap.proj 1).comp (Matrix.mulVecLin (Y⁻¹).val))
  have mV : ∀ v, v ∈ V ↔ ((Y⁻¹).val *ᵥ v) 1 = 0 := fun v => by simp [V]
  have YY : ∀ w, (Y⁻¹).val *ᵥ (Y.val *ᵥ w) = w := fun w => by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have inv : ∀ h ∈ H, ∀ v ∈ V, h.val *ᵥ v ∈ V := fun h hh v hv => by
    rw [mV] at hv ⊢
    have c0 := hn (Y⁻¹ * h * Y) (by rw [mem_conjSub]; convert hh using 1; group)
    have : (Y⁻¹).val *ᵥ (h.val *ᵥ v) = (Y⁻¹ * h * Y).val *ᵥ ((Y⁻¹).val *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_right]
    rw [this]
    generalize (Y⁻¹).val *ᵥ v = w at hv ⊢
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c0, hv, zero_mul, mul_zero, add_zero]
  rcases hI V inv with h | h
  · have : Y.val *ᵥ ![1, 0] ∈ V := (mV _).2 (by rw [YY]; simp)
    rw [h, Submodule.mem_bot] at this
    have := congrArg ((Y⁻¹).val *ᵥ ·) this
    simp only [YY, Matrix.mulVec_zero] at this
    simpa using congrFun this 0
  · have : Y.val *ᵥ ![0, 1] ∈ V := h ▸ Submodule.mem_top
    rw [mV, YY] at this
    simp at this
theorem sl_gen {p : ℕ} [CharP k p] (hp : p.Prime) {K : Subgroup (GL (Fin 2) k)} (hu : MatrixEntriesMem K 1 1 0 1) {n : ℕ}
    (hn : ¬ p ∣ n) (hv : MatrixEntriesMem K 1 0 n 1) {a b c d : k} (ha : a ∈ (⊥ : Subfield k)) (hb : b ∈ (⊥ : Subfield k))
    (hc : c ∈ (⊥ : Subfield k)) (hd : d ∈ (⊥ : Subfield k)) (e : a * d - b * c = 1) : MatrixEntriesMem K a b c d := by
  have := Fact.mk hp
  have m1 : MatrixEntriesMem K 1 0 0 1 := ⟨1, one_mem _, by simp [Matrix.one_fin_two]⟩
  have pu : ∀ m : ℕ, MatrixEntriesMem K 1 m 0 1 := fun m => by
    induction m with
    | zero => simpa using m1
    | succ m ih => convert ih.mul hu using 1 <;> push_cast <;> ring
  have pv : ∀ m : ℕ, MatrixEntriesMem K 1 0 (m * n) 1 := fun m => by
    induction m with
    | zero => simpa using m1
    | succ m ih => convert ih.mul hv using 1 <;> push_cast <;> ring
  have bot : ∀ t ∈ (⊥ : Subfield k), ∃ m : ℕ, t = m := fun t ht => by
    obtain ⟨x, rfl⟩ := (bot_le : (⊥ : Subfield k) ≤ (ZMod.castHom (dvd_refl p) k).fieldRange) ht
    exact ⟨x.val, by rw [ZMod.natCast_val, ZMod.castHom_apply]⟩
  have hU : ∀ t ∈ (⊥ : Subfield k), MatrixEntriesMem K 1 t 0 1 := fun t ht => by
    obtain ⟨m, rfl⟩ := bot t ht; exact pu m
  have n0 : (n : ZMod p) ≠ 0 := fun h => hn ((CharP.cast_eq_zero_iff (ZMod p) p n).1 h)
  have q1 : (((n : ZMod p)⁻¹).val : k) * n = 1 := by
    rw [ZMod.natCast_val, ← ZMod.castHom_apply (h := dvd_refl p), ← map_natCast (ZMod.castHom (dvd_refl p) k) n,
      ← map_mul, inv_mul_cancel₀ n0, map_one]
  have L1 : MatrixEntriesMem K 1 0 1 1 := by have := pv ((n : ZMod p)⁻¹).val; rwa [q1] at this
  have u1 := hU (-1) (neg_mem (one_mem _))
  have w : MatrixEntriesMem K 0 (-1) 1 0 := by convert (u1.mul L1).mul u1 using 1 <;> ring
  exact gen_sl w hU ha hb hc hd e
end TotallyRealModularity.DicksonIrreducibleSubgroup₂.DicksonSubgroupLemmas
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical OnePoint Matrix
open OnePoint
noncomputable section
namespace TotallyRealModularity.DicksonIrreducibleSubgroup₂.DicksonIrreducibleSubgroup
open TotallyRealModularity.D.k TotallyRealModularity.D.h TotallyRealModularity.DicksonIrreducibleSubgroup₂.DicksonSubgroupLemmas
variable {k : Type} [Field k]
theorem conjSub_conjSub {H : Subgroup (GL (Fin 2) k)} (Y Z : GL (Fin 2) k) : conjSub (conjSub H Y) Z = conjSub H (Y * Z) := by
  ext s; simp only [mem_conjSub, mul_inv_rev, mul_assoc]
theorem dickson_exists_conj_transvection_pair {p : ℕ} [IsAlgClosed k] [CharP k p] (hp : p.Prime) (h5 : 5 ≤ p) (H : Subgroup (GL (Fin 2) k))
    [Finite H] (hd : p ∣ Nat.card H)
    (hI : ∀ V : Submodule k (Fin 2 → k), (∀ h ∈ H, ∀ v ∈ V, h.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∃ (Y : GL (Fin 2) k) (n : ℕ), ¬ p ∣ n ∧ MatrixEntriesMem (conjSub H Y) 1 1 0 1 ∧ MatrixEntriesMem (conjSub H Y) 1 0 n 1 := by
  have := Fact.mk hp
  have h2 : (2 : k) ≠ 0 := fun e => by
    have := Nat.le_of_dvd (by norm_num) ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast e)); omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) p hd
  have gp : (x : GL (Fin 2) k) ^ p = 1 := by
    have := pow_orderOf_eq_one x; rw [hx] at this; simpa using congrArg Subtype.val this
  have g1 : (x : GL (Fin 2) k) ≠ 1 := fun e => hp.one_lt.ne' (by rw [← hx, show x = 1 from Subtype.ext e, orderOf_one])
  obtain ⟨P, hP⟩ : ∃ P : OnePoint k, (x : GL (Fin 2) k) • P = P := by
    by_cases hall : ∀ z : OnePoint k, (x : GL (Fin 2) k) • z = z
    · exact ⟨∞, hall ∞⟩
    · obtain ⟨P, P', hPP⟩ := two_gl h2 _ hall
      exact ⟨P, (hPP P).2 (Or.inl rfl)⟩
  obtain ⟨Y₁, hY₁⟩ := trans_gl P
  obtain ⟨g, eg⟩ : ∃ g : GL (Fin 2) k, (x : GL (Fin 2) k) = Y₁ * g * Y₁⁻¹ := ⟨Y₁⁻¹ * x * Y₁, by group⟩
  have mg : g ∈ conjSub H Y₁ := by rw [mem_conjSub, ← eg]; exact x.2
  rw [eg] at gp g1 hP
  have c0 : g.val 1 0 = 0 := smul_infty_eq_self_iff.1 (by rw [← hY₁] at hP; simpa [mul_smul] using hP)
  obtain ⟨ev, a0⟩ := eq_translation_of_pow_char_eq_one hp c0 (by rw [conj_pow] at gp; simpa using gp) (fun e => g1 (by rw [e]; group))
  obtain ⟨h, mh, hc⟩ := irr_tri hI Y₁
  set a := g.val 0 1
  set c := h.val 1 0
  set z := h.val 0 0 / c
  let T₀ : GL (Fin 2) k := ⟨!![1, z; 0, 1], !![1, -z; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩
  have hu₂ : MatrixEntriesMem (conjSub (conjSub H Y₁) T₀) 1 a 0 1 := Mm_of_exists_mem_val_eq (exists_mem_conjSub_val_eq_conj (P := !![1, z; 0, 1]) (Q := !![1, -z; 0, 1]) rfl rfl ⟨g, mg, ev⟩) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)
  set b := h.val 0 1 - z * h.val 1 1
  set d := c * z + h.val 1 1
  have hz : h.val 0 0 - z * h.val 1 0 = 0 := by simp only [z]; field_simp; ring
  have hh₂ : MatrixEntriesMem (conjSub (conjSub H Y₁) T₀) 0 b c d := Mm_of_exists_mem_val_eq (exists_mem_conjSub_val_eq_conj (P := !![1, z; 0, 1]) (Q := !![1, -z; 0, 1]) rfl rfl ⟨h, mh, Matrix.eta_fin_two _⟩) (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, b, d] <;>
      first | rfl | exact Or.inl rfl | linear_combination hz | linear_combination z * hz | ring)
  have b0 : b ≠ 0 := fun e => by
    obtain ⟨s, -, hs⟩ := hh₂
    have := s.det_ne_zero
    rw [Matrix.det_fin_two, hs] at this
    simp [e] at this
  have : Finite (conjSub H Y₁) := conjSub_fin Y₁
  have : Finite (conjSub (conjSub H Y₁) T₀) := conjSub_fin T₀
  set K := conjSub (conjSub H Y₁) T₀
  have : Finite (K.map (ph k)) := Finite.of_surjective _ ((ph k).subgroupMap_surjective K)
  have := Fintype.ofFinite (K.map (ph k))
  obtain ⟨U, hU, eU⟩ := hu₂
  have tu : IsTranslationBy (ph k U) a := ⟨(smul_infty_eq_self_iff (g := U)).2 (by simp [eU]), fun w => by
    change U • (w : OnePoint k) = _
    rw [smul_some_eq_ite]; simp [eU]⟩
  have hv : MatrixEntriesMem K 1 0 (a * c / b) 1 := by
    convert (hh₂.mul ⟨U, hU, eU⟩).mul hh₂.inv using 1 <;> field_simp <;> ring
  obtain ⟨h', hh', eh'⟩ := hh₂
  have o0 : ((0 : k) : OnePoint k) ∈ OrbitFinset (K.map (ph k)) ∞ := by
    have := invariant_orbitFinset _ (⟨ph k h', h', hh', rfl⟩ : K.map (ph k)) _ (self_mem_orbitFinset (G := K.map (ph k)) (∞ : OnePoint k))
    convert this using 1
    change _ = h' • (∞ : OnePoint k)
    rw [smul_infty_eq_ite]; simp [eh', hc]
  obtain ⟨V, hV, eV⟩ := hv
  have β0 : a * c / b ≠ 0 := div_ne_zero (mul_ne_zero a0 hc) b0
  have ot : (((a * c / b)⁻¹ : k) : OnePoint k) ∈ OrbitFinset (K.map (ph k)) ∞ := by
    have := invariant_orbitFinset _ (⟨ph k V, V, hV, rfl⟩ : K.map (ph k)) _ (self_mem_orbitFinset (G := K.map (ph k)) (∞ : OnePoint k))
    convert this using 1
    change _ = V • (∞ : OnePoint k)
    rw [smul_infty_eq_ite]; simp [eV, β0]
  obtain ⟨g', hg', tg'⟩ := transl hp h5 hU a0 tu o0 _ ot
  obtain ⟨n, hn, hUn⟩ := exists_translation_mem_of_projective hp hg' tg'
  have n0 : (n : k) ≠ 0 := fun e => hn ((CharP.cast_eq_zero_iff k p n).1 e)
  set μ := a * c / b / n
  have μ0 : μ ≠ 0 := div_ne_zero β0 n0
  let D : GL (Fin 2) k := ⟨!![1, 0; 0, μ], !![1, 0; 0, μ⁻¹], by simp [Matrix.one_fin_two, μ0],
    by simp [Matrix.one_fin_two, μ0]⟩
  refine ⟨Y₁ * T₀ * D, n, hn, ?_, ?_⟩
  · rw [← conjSub_conjSub, ← conjSub_conjSub]
    refine Mm_of_exists_mem_val_eq (exists_mem_conjSub_val_eq_conj (Y := D) (P := !![1, 0; 0, μ]) (Q := !![1, 0; 0, μ⁻¹]) rfl rfl hUn) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, μ] <;> field_simp
  · rw [← conjSub_conjSub, ← conjSub_conjSub]
    refine Mm_of_exists_mem_val_eq (exists_mem_conjSub_val_eq_conj (Y := D) (P := !![1, 0; 0, μ]) (Q := !![1, 0; 0, μ⁻¹]) rfl rfl ⟨V, hV, eV⟩) ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, μ] <;> field_simp
theorem dickson_conj_sl2_le_of_irreducible {p : ℕ} [IsAlgClosed k] [CharP k p] (hp : p.Prime) (h5 : 5 ≤ p) (H : Subgroup (GL (Fin 2) k))
    [Finite H] (hd : p ∣ Nat.card H)
    (hI : ∀ V : Submodule k (Fin 2 → k), (∀ h ∈ H, ∀ v ∈ V, h.val *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤) :
    ∃ Y : GL (Fin 2) k, ∀ s : GL (Fin 2) k, s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield k)) → Y * s * Y⁻¹ ∈ H := by
  obtain ⟨Y, n, hn, hu, hv⟩ := dickson_exists_conj_transvection_pair hp h5 H hd hI
  refine ⟨Y, fun s hs hb => ?_⟩
  obtain ⟨s', hs', es'⟩ := sl_gen hp hu hn hv (hb 0 0) (hb 0 1) (hb 1 0) (hb 1 1) (by rw [Matrix.det_fin_two] at hs; exact hs)
  rw [show s = s' from Units.ext ((es'.trans (Matrix.eta_fin_two _).symm).symm)]
  exact hs'
end TotallyRealModularity.DicksonIrreducibleSubgroup₂.DicksonIrreducibleSubgroup
namespace TotallyRealModularity
open CharactersWithLocalConditions AutomorphyLiftingStatement
theorem dicksonContainsSL2_holds : ResiduallyIrreducible.DicksonContainsSL2 := by
  intro l _ H h7 hf hd hI
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  exact DicksonIrreducibleSubgroup₂.DicksonIrreducibleSubgroup.dickson_conj_sl2_le_of_irreducible Fact.out (by omega) H hd hI
end TotallyRealModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
namespace TotallyRealModularity.ResiduallyIrreducible
def TotallyRealIrreducibleLifting : Prop := ∀ (l : ℕ) [Fact l.Prime] (w : G → (Ol l)ˣ) (F : Fld) (ρb : Rep 2 (kl l)), 24 < l → TR F →
  IsOddCyclotomicIrreducible F ρb → Q.IsPrimeToLOrderCharacter (Gal F) w → (∀ c ∈ Gal F, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w c = 1) → (∀ g ∈ Gal F, Q.eK w g * (ρb g).val.det = 1) →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → Q.InertiaPrimeToLOrNormSqOne F P ρb) →
  ∃ R : Rep 2 (Ol l), G.PotCrystallineOddWeightRep 1 0 F R ∧ (∀ g ∈ Gal F, Q.eQ w g * (gen R g).val.det = 1) ∧ ∀ g ∈ Gal F, red R g = ρb g
def TotallyRealIrreducibleLiftingOf : Prop := Q.KhareWintenbergerFixedDet → Q.TeichmullerFamilyAtL → Q.TeichmullerFamilyAwayFromL → Q.PtL → Q.PtT → Q.LocalPointsFiniteInertia → H.FinitenessOverCMField → IrreducibleImpliesAdequate → BaseEx → ResidualPotentialAutomorphyDisjoint → TotallyRealIrreducibleLifting
def SerreAnyIOf : Prop := TotallyRealIrreducibleLifting → FontaineMazurIrreducibleFiniteInertia → FiniteOrderUntwisting → SerreNebentypus.T.NebentypusFormOfModel → WeightTwoIffInfinitesimalCharacter → NumberFieldModelExists → ResiduallyIrreducibleStatements.SerreIrrAny
end TotallyRealModularity.ResiduallyIrreducible
end
