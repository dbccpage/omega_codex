import Gln.GaussianModel.ArthurParameters.ShtukaModuli.HasseInvariants.Flag
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.HasseInvariants.Lang
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.HasseInvariants.AmpleClass
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Covering.Proper
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.AlcoveWalls

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing S] [Algebra 𝔊.k S] [IsReduced S] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open Finset

theorem exists_surfaces (G : Chevalley C n) (w) (rank : ∀ i, ∃ j ≠ i, C.A i j ≠ 0) : ∃ N, ∀ (𝔊 : Ground) (𝔖 : Setup G 𝔊 w), N ≤ 𝔖.radius → 𝔖.Surfaces := by
  have facet (J : Finset (Fin w.length)) : ∃ y, (∀ a : C.AffRoot, a.Pos → 0 ≤ a.eval y) ∧ (#J ≤ 2 → ∀ j ∈ J, w[j].aff.eval y = 0) := by
    by_cases h : ∃ i j, J ⊆ {i, j}
    · obtain ⟨i, j, h⟩ := h
      obtain ⟨y, p, q, r⟩ := Node.exists_facet rank w[i] w[j]
      exact ⟨y, r, fun _ l m => (mem_insert.1 (h m)).elim (· ▸ p) fun m => mem_singleton.1 m ▸ q⟩
    refine C.exists_alcove.imp fun y p => ⟨fun a q => (p a q).le, fun two j m => (h ?_).elim⟩
    have := Nonempty.intro j
    exact ⟨j, ((card_le_one_iff_subset_singleton (s := J.erase j)).1 (by simp [m]; omega)).imp fun _ => subset_insert_iff.2⟩
  choose y alcove wall using facet
  choose N lang using fun J => exists_trivial (w := w) G (alcove J)
  obtain ⟨⟨A, le⟩, B, spec⟩ := And.intro (Finite.exists_le N) (exists_specialise G w)
  refine ⟨A + B, fun 𝔊 𝔖 large R _ _ _ π x eJ two e f p zero => ?_⟩
  obtain ⟨z, eμ, h⟩ := lang x.stratum 𝔊 𝔖 ((le _).trans (by omega)) R π x eJ fun j ne => wall _ two j (Shtuka.mem_stratum.2 ne)
  refine h e f p (by_contra fun ne => ?_)
  obtain ⟨o, ne, sub⟩ := spec 𝔊 𝔖 (by omega) R z e f p ne
  exact ne (zero o ((card_le_card fun j m => Shtuka.mem_stratum.2 fun e => Shtuka.mem_stratum.1 m (sub j j.2 (by rwa [Shtuka.moves, eμ]))).trans two))

theorem exists_hasFlag (G : Chevalley C n) (w) {a : C.Node → ℕ} (pos : ∀ s, 0 < a s) : ∃ Q, ∀ (𝔊 : Ground) (𝔖 : Setup G 𝔊 w), Q ≤ 𝔊.q →
    ∀ (c : ℕ) (S : Fin (w.length + 1) → System 𝔖), 0 < c → Embeds S → (∀ j, (S j).weight = c • hodgeWeight 𝔊 w a j) →
      (∀ l : Fin w.length, Matches 𝔖 l (S l.castSucc).weight (S l.succ).weight) → ∃ E : Embedding 𝔖, (∀ j, ∃ s, E.sys s = S j) ∧ E.HasFlag := by
  refine (exists_strata w a pos).imp fun Q h 𝔊 𝔖 large c S pc embeds weight same => ?_
  obtain ⟨h, ph, strata⟩ := h 𝔊 large
  let E : Embedding 𝔖 := ⟨_, S, embeds⟩
  obtain ⟨B, pB, dvd⟩ : ∃ B > 0, ∀ s, a s * (𝔊.q - 1) ∣ B :=
    ⟨_, prod_pos fun s _ => Nat.mul_pos (pos s) (Nat.sub_pos_of_lt 𝔊.F₀.one_lt_q), fun s => dvd_prod_of_mem (fun s => a s * (𝔊.q - 1)) (mem_univ s)⟩
  obtain ⟨τ, _, s, t, K, hasse, hs, ht⟩ := exists_isHasse (fun j => (S j).weight) (fun l => c * (a w[l] * (𝔊.q - 1) : ℕ)) (fun l => funext fun i => by
      obtain h | rfl | h := lt_trichotomy i l
      · simp [weight, hodgeWeight, h, h.le, h.ne]
      · simp [weight, hodgeWeight, Nat.cast_pred q_pos]; ring
      · simp [weight, hodgeWeight, h.not_ge, h.not_gt, h.ne']) same (E.weight fun j => (B * h j : ℕ)) fun J => by
    obtain ⟨u, hu, sum⟩ := strata J
    choose v e using dvd
    refine ⟨fun i => c * B * u i, fun l => v w[l] * (∑ j, h j * hodgeWeight 𝔊 w a j l + ∑ i, u i * meet 𝔊 w i l), by simpa [pc.ne', pB.ne'] using hu,
      fun l m => mul_eq_zero_of_right _ (sum l m), fun l => ?_⟩
    change (∑ j, ((B * h j : ℕ) : ℤ) • (S j).weight) l + _ = _
    simp only [weight, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul (α := ℤ), mul_add, add_mul, mul_sum, sum_mul, e w[l], Nat.cast_mul]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  have : ∑ l : Fin w.length, (K • (S l.castSucc).weight + K • (S l.succ).weight) ∈ E.weight.range :=
    sum_mem fun l _ => add_mem (E.weight.range.nsmul_mem ⟨_, E.weight_single l.castSucc⟩ K) (E.weight.range.nsmul_mem ⟨_, E.weight_single l.succ⟩ K)
  obtain ⟨g, e⟩ := this
  obtain ⟨T, flag⟩ := E.exists_hasFlag hasse (g := g) (fun j => Nat.mul_pos pB (ph j)) (e ▸ hs) (e ▸ ht)
  exact ⟨_, fun j => ⟨some j, rfl⟩, flag⟩

end ArthurParameters.Carrier
