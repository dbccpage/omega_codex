import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.GeneratedLattice
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.Ultrapower

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Seeds PartialClassEmbedding Native
open LatticeTranslates (spanned_mono)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

namespace Native.Limit
variable {P κ : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {A : Native X} (L : A.Limit) {g : κ → P → ℝ} {O D D' : P → ℝ} {Γ Z : A.Sub}

theorem lattice_self (up : ∀ j, 0 ≤ g j) : L.lattice g O Γ Γ D = L.hull Γ (D + O) := by
  rw [lattice, iSup_option]; simpa using fun j => spanned_mono (add_le_add_left (sub_le_self D (up j)) O)

theorem lattice_kills (up : ∀ j, 0 ≤ g j) (j) : L.lattice g O Γ Γ (D - g j) ≤ L.lattice g O Γ Z D := (L.lattice_self up).trans_le (le_iSup_of_le (some j) le_rfl)

theorem lattice_raise {s} (mem : s ∈ secs X (D' - D)) : L.lattice g O Γ Z D ≤ (L.lattice g O Γ Z D').comap (L.host.y (raise s)) := L.y_raise s ▸ L.lattice_keeps (mem_sections_iff_termwise.1 mem)

end Native.Limit

set_option maxHeartbeats 800000 in
theorem exists_lattices (d : ℕ) [NeZero d] (K : ℕ) (lag : ℕ := 0) : ∃ (N : ℕ) (C : ℝ≥0), 4 ≤ C ∧ K + 3 * d + 2 ≤ N ∧ ∀ {P : Type} (κ : Type) [Divisors P] [Fintype κ] {X : Model P d} {H}, IsConvex H →
    IsLarge H → ∀ δ ∈ Set.Ioc (0 : ℝ) 1, ∀ m, ∀ η > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ ε > 0, ∀ {I : Type} {B : Base X} {l : Filter I} {𝔅 wide β s a} (S : Scales κ B H l), B.Spans 𝔅 wide → S.IsSmall N →
      S.IsSteady β ε s a lag → 1 ≤ s → a ∈ Set.Ioc 0 1 → ∃ U, IsConvex U ∧ (2 * d : ℝ) • H ≤ U ∧ ∀ {A : I → Native X} (L : ∀ i, (A i).Limit) {Γ Z : ∀ i, Deg (S.h i) → _} {x : I → ℝ} {ζ},
        (∀ᶠ i in l, (A i).Quotient (S.T i) (S.g i) N δ m η ζ (Γ i) (Z i) (x i) ∧ ∀ D, (L i).Keeps (Γ i D)) →
        letI h (i) := (convex P).polar (S.h i); letI V (k i) := cond k (Γ i) (Z i)
        letI W (k i) := (L i).lattice (S.g i · |>.1) (U + (2 * d : ℝ) • (S.E i).1) (Γ i (d • h i)) (V k i (d • h i))
        (∀ τ R : ℝ, ∃ M : ℝ≥0, ∀ k (F : I → P → ℝ), (∀ᶠ i in l, IsConvex (F i) ∧ F i ∈ Set.Icc 0 (R • (S.E i).1)) →
          (S.limit L).Rows wide τ M (2 * d * M * ·) fun a i => W k i (F i + (a.1 • H + a.2 • (S.E i).1))) ∧
        ∀ᶠ i in l, (∀ n ≤ K, (∀ k, 𝔤 (W k i ((n + θ) • (S.h i).1)) ⊥ ≤ lengths (V k i) n + ↑(C * η) ∧ lengths (V k i) n ≤ m) ∧
            𝔤 (W true i ((n + θ) • (S.h i).1)) (W false i ((n : ℝ) • (S.h i).1)) ≤ 𝔤 (Γ i ((n + 3 * d : ℝ) • h i)) (Z i ((n + 3 * d : ℝ) • h i)) + ↑(((d + 2) ^ N + 3) * η)) ∧
          ∃ b : Bool → _ → ℝ, (∀ g ∈ β, |b true g - b false g - x i| ≤ s * C * (η + a * ζ)) ∧ ∀ k, (L i).host.TranslatesApproximateTest (S.T i) H β K θ (m / η) (C * η) (W k i 0) (lengths (V k i)) (b k) := by
  refine (exists_uniformLattices d K lag).imp fun N => .imp fun C ⟨four, far, calm⟩ => ⟨four, far, fun {P} κ _ _ X H cv large δ narrow m η pos => ?_⟩
  filter_upwards [calm κ (X := X) cv large δ narrow m η pos, Ioo_mem_nhdsGT narrow.1] with θ ⟨ε, pε, calm⟩ ⟨pθ, lt⟩
  refine ⟨ε, pε, fun {I B l 𝔅 wide β s a} S spans little steady ls la => (calm S little steady ls la).imp fun U ⟨nef, above, calm⟩ => ⟨nef, above, fun {A} L Γ Z x ζ q => ?_⟩⟩
  have big (i) : X.IsBig (S.h i) := large.isBig (S.h i).2 (S.eq i ▸ le_add_of_nonneg_right (S.up i))
  have tame : ∀ᶠ i in l, ∀ k, ∃ a, (A i).Tame (S.T i) N δ m η (cond k (Γ i) (Z i)) a := q.mono fun _ q => let ⟨_, u, v⟩ := q.1.tame; Bool.forall_bool.2 ⟨⟨_, v⟩, _, u⟩
  constructor
  · intro τ R
    obtain ⟨u, le, more⟩ := ((large.eventually_le nef).and (eventually_ge_atTop R)).exists
    refine (exists_rows_lattice κ X τ m cv large u).imp fun M rows k F good => rows S spans little nef ⟨above, le⟩ L ((good.and tame).mono fun i ⟨o, tame⟩ => ?_)
    have size (k) := (tame k).choose_spec.size (L i) (big i) (g := 0) (t := 1) le_rfl (by norm_cast; omega)
    simp only [one_smul, Submodule.coe_zero, sub_zero] at size
    exact ⟨o.1, ⟨o.2.1, o.2.2.trans (smul_le_smul_of_nonneg_right more (S.up i))⟩, List.forall_mem_cons.2 ⟨size true, List.forall_mem_singleton.2 (size k)⟩⟩
  filter_upwards [calm L q, tame] with i ⟨gap, b, close, calm⟩ tame
  choose _ tame using tame
  refine ⟨fun n o => ?_, b, close, fun k g o => (calm k g o).imp fun _ => .imp_right <| .imp_right fun e s o =>
    (e s o).trans (Submodule.comap_mono (le_iSup_of_le Option.none (spanned_mono (by simp))))⟩
  have near (k) : 𝔤 ((L i).lattice (S.g i · |>.1) (U + (2 * d : ℝ) • (S.E i).1) (Γ i (d • (convex P).polar (S.h i))) (cond k (Γ i) (Z i) (d • (convex P).polar (S.h i))) ((n + θ) • (S.h i).1))
      ((L i).lim (cond k (Γ i) (Z i) ((n + 3 * d : ℝ) • (convex P).polar (S.h i)))) ≤ ↑(η + η) := by
    have deg (g : P → ℝ) : (n + θ) • (S.h i).1 - g + (U + (2 * d : ℝ) • (S.E i).1) ≤ (n + θ) • H + (n + θ) • (S.E i).1 + (U + (2 * d : ℝ) • (S.E i).1 - g) := le_of_eq (by rw [S.eq]; module)
    exact (Gauge.mono_left _ (iSup_le (Option.forall.2 ⟨le_sup_of_le_left (le_sup_of_le_right (spanned_mono (deg _))),
      fun j => le_sup_of_le_right (le_iSup_of_le j (le_sup_of_le_right (spanned_mono (deg _))))⟩))).trans (gap (cond k (Γ i) (Z i)) (by cases k <;> simp) n o (n + θ) ⟨by positivity, by linarith⟩)
  have len (k) : _ = (lengths (cond k (Γ i) (Z i)) n : ℝ≥0∞) := (ENNReal.coe_toNNReal ((tame k).finite _)).symm
  refine ⟨fun k => ⟨(Gauge.triangle ..).trans ((add_le_add ((near k).trans (ENNReal.coe_le_coe.2 (by rw [← two_mul]; gcongr; exact four.trans' (by norm_num))))
    (((L i).gauge_bot _).trans (len k).le)).trans_eq (add_comm ((C * η : ℝ≥0) : ℝ≥0∞) _)), ENNReal.coe_le_coe.1 ((len k).ge.trans ((Gauge.mono_left _ ((tame k).mono
      (smul_le_smul_of_nonneg_right (by norm_cast; omega) (big i).nonneg))).trans (tame k).bounded))⟩, ?_⟩
  have fills := (Gauge.mono_left _ ((L i).mono ((tame false).mono (a := (n + 3 * d : ℝ) • (convex P).polar (S.h i)) (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right narrow.1.le)
    (big i).nonneg)))).trans ((tame false).close (L i) (n := n) (by omega))
  refine (Gauge.anti_right _ (le_iSup_of_le Option.none (spanned_mono ?_))).trans ((Gauge.triangle ..).trans ((add_le_add (near true)
    ((Gauge.triangle ..).trans (add_le_add ((L i).gauge ..) fills))).trans_eq (by simp only [Bool.cond_true, Bool.cond_false]; push_cast; ring)))
  dsimp only [Option.elim]; grw [← above, S.eq]; exact le_of_eq (by module)

end FormsAsCovers.Summit.Diagonal
