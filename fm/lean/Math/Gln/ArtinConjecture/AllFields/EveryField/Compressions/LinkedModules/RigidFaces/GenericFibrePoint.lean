import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.EndColumn.FibreColumn
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.EndColumn.Simple
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Main
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {C : Cut n} {𝔶 : Ideal (𝒰 W D.K n)}

theorem far_fibre (y : IsBase A 𝔶) (fits : b + 2 * D.b ≤ C.k) {m : Fin (n + 1)} (hm : ∀ i, i ≠ m ↔ C.c ≤ i.1 ∧ i.1 ≤ C.c + C.k) :
    ∀ᶠ S in far A, ∀ 𝔰, 𝔰 = sat (EndColumn.fibre S 𝔶 (zeroSetCondition D (C.c + b) .univ) C) 𝔶 → Purity₃.Btw ((zeroSetCondition D (C.c + b) .univ).diag.all W n S) 𝔰 𝔶 ∧ summand 𝔰 C.c C.k = summand 𝔶 C.c C.k ∧
      ∀ v I J, SameOn 𝔰 v {g | g.1 ∈ v.1.place.I ∧ D.K.ε g = 1} I J → (m ∈ I ↔ m ∈ J) := by
  have a : (zeroSetCondition D (C.c + b) .univ).At 𝔶 := y.eventually_isUnobstructed.exists.elim fun _ U => U.at_of_std (b := C.c + b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩
  filter_upwards [y.eventually_isUnobstructed, EndColumn.far_smooth C y a rfl trivial]
  rintro S U ⟨sm, on⟩ _ rfl
  have q := y.prime
  have R := Sh.RegularPoints.regAt_fibre sm (a.le (Sh.RegularPoints.p_mem trivial))
  have le := sat_le q R.le le_rfl
  refine ⟨⟨R.isPrime_sat, le_sup_left.trans (le_sat q), le⟩, (Ideal.comap_mono (f := C.constituentSubMap W D.K) le).antisymm (Ideal.map_le_iff_le_comap.1 (le_sup_right.trans (le_sat q))), fun v I J s => ?_⟩
  obtain ⟨ν, g, x, one⟩ := ClearPoints.exists_inertial v
  obtain ⟨d, hd, H⟩ := ClearPoints.exists_twist U ⟨q, U.diag_le a, le_rfl⟩ ν {m} (fun i e w => by
    obtain ⟨_, w⟩ := Option.ne_none_iff_exists'.1 w
    have := (RankInduction₂.FlaggedLoci.blk_wt.1 w).1.2
    exact ((hm i).2 (by omega) e).elim) (fun h => h.elim) (i := m) (I := {m}) (J := ∅) rfl (fun _ _ h => h) (by simp)
  have := ArtinAllFieldsProofs.DualNumberSmoothLocus.isCNL_quotient_prime_of_sols_le U.smooth.mem
  exact on.free C inferInstance (fun _ => Ideal.Quotient.eq_zero_iff_mem) R trivial hd ((H g).2 one) hm (s.2 g x)

theorem exists_column (e : C.k' = 0) (y : IsBase A 𝔶) (fits : b + 2 * D.b ≤ C.k) : ∀ᶠ S in high A, ∃ 𝔰, Column C (C.c + b) 𝔶 S 𝔰 := by
  obtain ⟨m, em, hm⟩ : ∃ m : Fin (n + 1), (∀ i, i.1 = C.c' → i = m) ∧ ∀ i, i ≠ m ↔ C.c ≤ i.1 ∧ i.1 ≤ C.c + C.k := by
    have := C.sum
    have : C.c = 0 ∧ C.c' = C.k + 1 ∨ C.c = C.k' + 1 ∧ C.c' = 0 := by rw [Cut.c, Cut.c']; cases C.first <;> simp
    exact ⟨⟨C.c', by omega⟩, fun _ h => Fin.ext h, fun i => by simp only [Ne, Fin.ext_iff]; omega⟩
  have en : EndColumn.IsEnd C.c C.k m := fun i => (hm i).trans ⟨fun h => Summands₂.sh_surj (Summands₂.cut_le C) i h.1 h.2, fun ⟨j, h⟩ => by rw [← h, Summands₂.sh_val (Summands₂.cut_le C)]; omega⟩
  obtain ⟨𝔭, eq⟩ : ∃ 𝔭 : D.K.Lev → Ideal (𝒰 W D.K n), ∀ S, 𝔭 S = sat (EndColumn.fibre S 𝔶 (zeroSetCondition D (C.c + b) .univ) C) 𝔶 := ⟨_, fun _ => rfl⟩
  have H := (far_fibre y fits hm).mono fun S h => h _ (eq S)
  have mod : ∀ᶠ S in far A, 𝔭 S ≤ 𝔶 ∧ Nonempty (Sh.RegularPoints.Model S (𝔭 S)) := (H.and far_isLevel).mono fun S ⟨⟨w, _⟩, lev⟩ =>
    have ⟨s, c⟩ := sup_le_iff.1 w.ge
    ⟨w.le, Sh.RegularPoints.nonempty_model lev.1 w.prime s (c (Sh.RegularPoints.p_mem trivial)) fun j => c (Cond.Eqn.mem (.zero j trivial))⟩
  have acc := eventually_all.2 fun i => eventually_imp_distrib_left.2 (EndColumn.far_corank (i := i) y en eq mod)
  obtain ⟨S, ⟨⟨w, tr, fr⟩, ⟨-, ⟨M⟩⟩, acc, lev⟩, hS⟩ := (((H.and (mod.and (acc.and far_isLevel))).filter_mono high_le).and
    (q := fun S => S.Large) (mem_inf_of_right (mem_principal_self _))).exists
  obtain ⟨s, c⟩ := sup_le_iff.1 w.ge
  obtain ⟨K⟩ := M.flags lev.1 c
  have free {i} (ne : i ≠ m) (v) (h : Wild v ∨ v.place ∈ A.set) : ∃ g ∈ Dec v, M.Q.χ i g ≠ M.Q.χ m g := by
    refine h.elim (fun h => ?_) fun a => ⟨_, frob_mem v, fun e => y.sep a ne (w.le (M.eq_iff.1 e))⟩
    by_contra! e
    refine ne.symm (Finset.mem_singleton.1 ((fr ⟨v, h⟩ {i} {m} ⟨rfl, fun g _ => ?_⟩).2 (Finset.mem_singleton_self m)))
    have eq {a b} : a - b ∈ 𝔭 S ↔ M.f a = M.f b := by rw [← sub_eq_zero, ← map_sub, M.ker]
    have δ (i) := (M.diag_eq ⟨v, h⟩ g i).trans (eq.1 (c (Cond.Eqn.mem (.chr ⟨v, h⟩ g i))))
    rw [Finset.prod_singleton, Finset.prod_singleton, eq, ← δ, ← δ, eq.1 (M.eq_iff.1 (e g g.2))]
  have pos {i l : Fin (n + 1)} (lt : i < l) (h : i.1 = C.c' ∨ l.1 = C.c') : (∀ v, Wild v ∨ v.place ∈ A.set → ∃ g ∈ Dec v, M.Q.χ i g ≠ M.Q.χ l g) ∧ M.z.corank i l ≤ GaloisCoincidences.adj i l := by
    obtain rfl | rfl := h.imp (em i) (em l)
    · rw [corank_symm M.zero lev.2, GaloisCoincidences.adj_comm]
      exact ⟨fun v h => (free lt.ne' v h).imp fun _ => And.imp_right Ne.symm, acc _ lt.ne' M fun v h => free lt.ne' v (.inl h)⟩
    · exact ⟨free lt.ne, acc _ lt.ne M fun v h => free lt.ne v (.inl h)⟩
  filter_upwards [high_le (far_ge lev.1), mem_inf_of_right (mem_principal_self _), eventually_all.2 fun i : Fin (n + 1) => eventually_all.2 fun l : Fin (n + 1) =>
    eventually_imp_distrib_left.2 fun lt : i < l => eventually_imp_distrib_left.2 fun h : i.1 = C.c' ∨ l.1 = C.c' =>
      Sh.RegularPoints.high_pos lev.1 hS K.zero (K.spans y w.le) lt (by rw [K.χ_eq]; exact (pos lt h).1)
        ((K.corank y w.le lev hS lt fun v w => (pos lt h).1 v (.inl w)).trans_le ((pos lt h).2.trans (if_congr (by omega) rfl rfl).le))] with T ST hT pos
  obtain ⟨x, chr, -, rat, -⟩ := M.torus K.ψ K.ker K.zero K.ψ_χ ST hT
  have q := w.prime
  have s' := (sols_anti ST).trans s
  refine ⟨𝔭 S, ⟨q, sup_le s' c, w.le⟩, tr, fun v I J h i e => em i e ▸ fr v I J h, .inr <| Purity₃.FaceLemmas.sums_column (b := C.c + b) e q (sup_le s' (le_trans ?_ c))
    (c (Sh.RegularPoints.p_mem trivial)) (fun j => c (Cond.Eqn.mem (.zero j trivial))) (Ideal.Quotient.mk (𝔭 S)) (Smo.isCompleteNoetherianLocal_quotient_of_le s le_rfl q) inferInstance
    (.of_surjective _ Ideal.Quotient.mk_surjective) (fun _ => Ideal.Quotient.eq_zero_iff_mem) chr fun i l lt h => by rw [rat]; exact pos i l lt h ST⟩
  refine Ideal.span_le.2 fun _ h => Cond.Eqn.mem ?_
  cases h with
  | w => exact .w
  | tri v g i k a => exact .tri v g i k a
  | chr v g i => exact .chr v g i
  | tors v g j a => exact .tors v g j a
  | wt v g i h a b => exact .wt v g i h a b
  | zero j => exact .zero j trivial
  | cut v g i k a => exact a.elim fun _ h => h.1.elim
  | half _ _ _ _ a | tie _ _ _ _ a | modp _ a => exact a.elim

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
