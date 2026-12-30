import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.ArithmeticRepresentations.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.Poles

open NumberField Filter RamanujanSelberg Matrix
noncomputable section
namespace GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Link GeneralLinearForms.Local
open GeneralLinearForms.LanglandsGroupStatements (IsWeaklyAutomorphic)
open GeneralLinearForms.ExactTransfers (HasIsobaricInfinitesimalCharacter₂)
variable {K : Type} [Field K] [NumberField K]

namespace Weighted
theorem sqrt_ne (v : Pl K) : (√(q v) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (q_pos v)).ne'
theorem shift_scale (m : ℤ) (a : ℕ) (α : Sys K) : shift m (scale a α) = weighted (2 * m + a) α := funext fun v => by
  have sq : (√(q v) : ℂ) ^ (2 : ℤ) = q v := by exact_mod_cast Real.sq_sqrt (q_pos v).le
  simp only [weighted, shift, scale, Multiset.map_map, zpow_add₀ (sqrt_ne v), _root_.zpow_mul, sq, zpow_natCast]
  exact Multiset.map_congr rfl fun _ _ => (mul_assoc ..).symm
theorem weighted_sum {s : ℕ} (w : ℤ) (c : Fin s → Sys K) : weighted w (∑ i, c i) = ∑ i, weighted w (c i) := funext fun v => by
  simp only [weighted, Finset.sum_apply]
  exact map_sum (Multiset.mapAddMonoidHom _) _ _
theorem weighted_inj {w : ℤ} {a b : Sys K} {v} (h : weighted w a v = weighted w b v) : a v = b v :=
  Multiset.map_injective (mul_right_injective₀ (zpow_ne_zero _ (sqrt_ne v))) h
theorem norm_weighted {w : ℤ} {a : Sys K} {v} (h : ∀ z ∈ a v, ‖z‖ = 1) : ∀ z ∈ weighted w a v, ‖z‖ = √(q v) ^ w := fun z m => by
  obtain ⟨y, my, rfl⟩ := Multiset.mem_map.1 m
  simp [h y my, abs_of_nonneg (Real.sqrt_nonneg _)]
theorem lr_sum (api : LocalRootRules K) {ι : Type} (t : Finset ι) {c : ι → Sys K} (w : ∀ i, IsWeaklyAutomorphic (c i)) : lr (∑ i ∈ t, c i) = ∑ i ∈ t, lr (c i) := by
  induction t using Finset.cons_induction with
  | empty => exact api.add.1
  | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, api.add.2 _ _ (w i) (IsWeaklyAutomorphic.sum t c fun i _ => w i), ih]
theorem sum_replicate {ι : Type} (t : Finset ι) (n : ι → ℕ) : ∑ i ∈ t, Multiset.replicate (n i) (0 : ℝ) = Multiset.replicate (∑ i ∈ t, n i) 0 := by
  induction t using Finset.cons_induction <;> simp_all [Multiset.replicate_add]
end Weighted
open Weighted

theorem s_form (t : AdelicTransferComparison.Transfers) (P : St_pole K) (Z : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Zeros K ℓ) {ℓ : ℕ} [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) : St_form K j := by
  rintro d r w a ar ⟨un, M⟩
  have An := MainTheorems₃.analytic t
  have api := An.systems K
  have ur := G.ur (An.ramanujan K).1
  obtain ⟨-, hl2, -, -, hl5, -⟩ := Main.Top.exact_transfers_aux_one K
  obtain ⟨Y, β, L, -, M'⟩ := (steps t K j).onto r ar
  replace L := L.congr ((steps t K j).tr.inj _ r _ _ M' M)
  obtain ⟨c, a', m, H, e⟩ := s_split t K Y _ L
  simp only [shift_scale] at e
  have sat := eventually_all.2 fun k => (H k).1
  have one (k) : ∀ᶠ v in cofinite, ∀ z ∈ c k v, ‖z‖ = 1 := (H k).1.mono fun v s => ur _ v _ s
  have hw (k) : 2 * m k + a' k = w := by
    obtain ⟨-, v, ⟨e, s, u⟩, -⟩ := (s_dense K _ (Eventually.and e ((H k).1.and un))).nonempty
    obtain ⟨z, mz⟩ := Multiset.card_pos_iff_exists_mem.1 (show 0 < (weighted (2 * m k + a' k) (c k) v).card by
      simpa [weighted, s.1] using (Y.f k).pos)
    have h1 := norm_weighted (ur _ v _ s) z mz
    have h2 := norm_weighted (w := w) u z (by rw [e, Finset.sum_apply]; exact Multiset.mem_sum.2 ⟨k, Finset.mem_univ _, mz⟩)
    have : 1 < √(q v) := Real.lt_sqrt_of_sq_lt (by linarith [(Main.Top.numberFieldPlaces_residueCard_holds K).1 v])
    exact zpow_right_injective₀ (by linarith) this.ne' (h1.symm.trans h2)
  simp only [hw] at e
  have ea : a =ᶠ[cofinite] ∑ k, c k := e.mono fun v e => weighted_inj (e.trans (congrFun (weighted_sum w c) v).symm)
  have hx : Y = ⟨Y.r, Y.f, fun _ => -(w : ℝ) / 2⟩ := by
    obtain ⟨_, _, x⟩ := Y
    congr 1; funext k
    have := (H k).2.2
    rw [← hw k]; push_cast; simp only at this; linarith
  have has : Has ⟨Y.r, Y.f, 0⟩ a := ⟨fun _ => rfl, (sat.and ea).mono fun v h => (LocalInverseRoots.sat_iff fun _ => rfl).2 ⟨_, h.1, h.2.trans (Finset.sum_apply ..)⟩⟩
  have pieces (ℓ : ℕ) [Fact ℓ.Prime] (j : PadicAlgCl ℓ ≃+* ℂ) (k) : ∃ u : LAdicRep K ℓ (Y.f k).n,
      Irreducible u ∧ Arithmetic u ∧ PureOf j u w (c k) ∧ HasPole (c k) (tateRank u w) := by
    have h := steps t K j
    obtain ⟨_, tw, -, T⟩ := h.tate
    obtain ⟨d, r, irr, ⟨un, int⟩, M⟩ := h.mot _ _ ((h.par _ _ _ (H k).1 (H k).2.1).2 ℓ _)
    obtain rfl := h.tr.card d (Y.f k).n r _ M ((H k).1.mono fun v s => by simpa [scale] using s.1)
    obtain ⟨-, -, x, -, y, z⟩ := (T _ r).2 (m k)
    have p : PureOf j (tw _ (m k) r) w (c k) := ⟨one k, by simpa only [shift_scale, hw] using (z j).1 _ M⟩
    obtain ⟨n, hn, -, en⟩ := (Z ℓ j _ _ (y ⟨un, 0, int⟩)).2 _ _ p
    exact ⟨_, x irr, y ⟨un, 0, int⟩, p, en (.inl (x irr).semisimple) ▸ hn⟩
  choose u₀ _ _ _ pole using pieces ℓ j
  choose l T hl _ W lrc _ using fun k => (An.riemann K).2.2.1 (Y.f k) (H k).1.toFinset (c k) fun v m => by_contra fun n => m ((Set.Finite.mem_toFinset _).2 n)
  have hT (k) := P.whole _ _ _ _ (pole k) ((H k).1.mono fun v s => (lrc k v).2 _ s) (W k)
  have wa (k) : IsWeaklyAutomorphic (c k) := (api.sat ⟨1, fun _ => Y.f k, 0⟩ (c k) ⟨fun _ => rfl, (H k).1.mono fun v s => ⟨fun _ => c k v, fun _ => s, by simp⟩⟩).1
  have lra : lr a =ᶠ[cofinite] a := has.2.mono fun v s => (api.sat _ _ has).2 v _ s
  have pa := P.sum _ a c _ ea pole
  have Wa := Link.Y.Whole.sum api Finset.univ wa W
  rw [Whole, ← api.congr _ _ ea, Finset.sum_comm] at Wa
  simp only [hT, sum_replicate] at Wa
  refine ⟨⟨Y.r, Y.f, 0⟩, c, l, fun k => tateRank (u₀ k) w, has, hx ▸ L, fun k => ⟨(H k).1, hl k, hT k ▸ W k⟩, lra, (api.congr _ _ ea).trans (lr_sum api _ wa), ?_, pa, Wa,
    fun l' T W => P.whole _ _ _ _ pa lra W, fun ℓ' _ j' => ?_⟩
  · have := hl2 _ a _ (hl5 _ c l 0 hl) (ea.mono fun v e => by simp [e, Finset.sum_apply])
    convert this using 1
    funext τ; simp [Finset.sum_apply]
  · choose u i ar p po using pieces ℓ' j'
    have h := steps t K j'
    exact ⟨u, fun k => ⟨i k, ar k, p k, P.uniq _ _ _ (pole k) (po k)⟩, fun d r ⟨_, M⟩ =>
      ⟨h.tr.card _ _ r _ M (L.1.mono fun _ => card_sat), h.irreducible t r Y _ L M, h.tr.sum _ _ r _ u _ (M.congr e) fun k => (p k).2⟩⟩

end GeneralLinearForms.Reciprocity.ArithmeticRepresentations₂
