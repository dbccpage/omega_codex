import Gln.GaussianModel.AllRanks.ShtukaLowerBound.Legs
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.DeterminantScaling
import Gln.GaussianModel.AllRanks.Heights.FarCycle
import Gln.GaussianModel.AllRanks.Growth.Tame
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.GenericCrossings

noncomputable section
namespace Grand
open GaussianFoundations Filter Lower FarHeightComposite Chow
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n]

theorem Setting.upLow_tame (𝓖 : Setting L n) : (heights 𝓖.sights).UpLow (2 * frank n) Sht.IsTame := by
  refine ⟨.mul, fun ne e => ?_, ⟨2, fun N t tame two x => ((Sht.dimLe L n).up_units (𝒯 := Sht.IsTame) .one .mul (fun t _ x => x.flow t) tame x.over two).imp fun O h =>
    ⟨h.1, by simpa using h.2.1 _ 1 scales_heights (by simpa), by push_cast; linarith [h.2.2]⟩⟩, ?_⟩
  · obtain ⟨B, b, l, ne⟩ := ((Sht.tameData L n).frequently.and_eventually (Eventually.and (Metric.ball_mem_nhds _ e) (eventually_ne_nhds ne))).exists
    exact ⟨B, _, l, ⟨B, ne, b, rfl⟩, (isFinite_sys (Count.over_top.2 ne) b.2.bdl _).choose_spec⟩
  obtain ⟨A, a, o, h⟩ := (Sht.tameData L n).exists_gains 𝓖.isUnits 𝓖.stable (fun j s m t p => (𝓖.tracks (𝓖.edge j) s m t p).mono_left Nat.hyperfilter_le_atTop)
    (one_pos.trans_eq 𝓖.vol_cube.symm)
  exact (h _).imp fun _ h => ((eventually_ge_atTop 1).mono fun t one => let ⟨s, p, h⟩ := h t one
    ⟨_, Submonoid.pow_mem ⟨⟨{X | Sht.IsTame X}, Sht.IsTame.mul⟩, Sht.IsTame.one⟩ (Sht.IsTame.flow s ⟨A, Count.over_top.1 o, a, rfl⟩) p, h⟩).frequently

variable [HasFarUnits (matrices L) n] (two : 2 ≤ frank n)
include two

theorem Lower.exists_low (μ) : ∃ S : Finset (FarHeightComposite L n), (∀ s ∈ S, ∃ H, s = second H ∨ s = first μ H) ∧ ∀ ⦃S'⦄, S ⊆ S' → ∀ ⦃T : Set (FarHeightComposite L n)⦄, T.Countable →
    ∃ 𝓖 : Setting L n, 𝓖.sights = S' ∧ ∀ s ∈ T, ∀ ψ, s.Agrees atTop (𝓖.u ψ) ψ := by
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' two
  exact (FarCycle.nonempty_farData (m := m + 1) L n e).some.exists_low e (Sht.tameData L _) μ

theorem exists_setting (S : Finset (FarHeightComposite L n)) {T : Set (FarHeightComposite L n)} (c : T.Countable) :
    ∃ 𝓖 : Setting L n, S ⊆ 𝓖.sights ∧ ∀ s ∈ T, ∀ ψ, s.Agrees atTop (𝓖.u ψ) ψ := by
  classical
  obtain ⟨S', -, low⟩ := exists_low (L := L) two (Classical.arbitrary _)
  obtain ⟨𝓖, e, h⟩ := low (S'.subset_union_left (s₂ := S)) c
  exact ⟨𝓖, e ▸ Finset.subset_union_right, h⟩

theorem Setting.exists_large (S : Finset (FarHeightComposite L n)) : ∃ 𝓖 : Setting L n, S ⊆ 𝓖.sights := (exists_setting two S Set.countable_empty).imp fun _ => And.left

theorem Setting.num_eq_smul (𝓖 𝓖' : Setting L n) : ∃ c > (0 : ℝ), 𝓖.numbers.num = c • 𝓖'.numbers.num := proportional 𝓖 𝓖' (exists_large two)

theorem Setting.num_map (𝓖 : Setting L n) {h : GL (Fin n) 𝔸} (lin : h ∈ linearGL n) (x) : 𝓖.numbers.num (Chow.map (DistribSMul.toAddMonoidHom _ h) x) = 𝔸.absDet h ^ frank n * 𝓖.numbers.num x := by
  obtain ⟨S, shape, low⟩ := exists_low (L := L) two (Classical.arbitrary _)
  obtain ⟨𝓗, rfl, -⟩ := low le_rfl Set.countable_empty
  obtain ⟨c, -, e⟩ := 𝓖.num_eq_smul two 𝓗
  have := LinearMap.congr_fun (num_comap 𝓗 (exists_large two) shape lin) x
  simp only [Numbers.comap_num, e, LinearMap.smul_apply, smul_eq_mul] at this ⊢
  rw [this, mul_left_comm]

theorem Setting.num_act (𝓖 : Setting L n) {h : GL (Fin n) 𝔸} (lin : h ∈ linearGL n) (Δ : Fin (2 * frank n) → Val (Exponent n) → ℝ) (p : ∀ i, IsPolytope (Δ i)) :
    𝓖.numbers.num (∏ i, of fun G => Δ i (G.comp (DistribSMul.toAddMonoidHom (Exponent n) h))) = 𝔸.absDet h ^ frank n * 𝓖.numbers.num (∏ i, of (Δ i)) := by
  simp only [← 𝓖.num_map two lin, map_prod, Chow.map_of _ (p _).toric]

end Grand
