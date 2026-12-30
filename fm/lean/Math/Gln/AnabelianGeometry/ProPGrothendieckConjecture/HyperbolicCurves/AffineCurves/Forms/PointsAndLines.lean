import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.HomTheorem.InducedMaps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.KernelLemma.Main

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionLimitTower
open scoped Pointwise Matrix
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {O : Subgroup Q} {r : ℕ} {x : Fin (r + 1) → Q}
theorem exists_linearMap_form_of_cocycle (ec' : CharactersCocyclesFromValues) (co : RestrictionCompositionFormRules) (hp : p ≠ 2) (A : Cu X Q) (r1 : 1 ≤ r) (fr : Fr p O x) {ψ : Q → ℂ_[p]} (z : NodalCurveWithGroup.IsCharacterCocyclePair O ψ 0) :
    ∃ T : (Fin (r + 1) → ℂ_[p]) →ₗ[ℂ_[p]] (A.P → ℂ_[p]), LinearMap.ker T = A.Fi O x ψ ∧ ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c = T (c ∘ x) := by
  have E := fun w => (ec' p Q O r x hp r1 fr).2.2.2.1 ψ w z
  have C := (co p X hp A.t A.B A.J Q A.π A.mp ⟨O, fr.1⟩).2 ψ
  have k : ∀ c, NodalCurveWithGroup.IsCharacterCocyclePair O ψ c → A.bz ψ c = A.bz ψ (ec O x ψ (c ∘ x)) := fun c zc => (C c zc).1 ψ _ (fun _ _ => rfl) ((E _).2.2.2 ψ c zc rfl rfl).2
  have l : ∀ (a : ℂ_[p]) w w', A.bz ψ (ec O x ψ (a • w + w')) = a • A.bz ψ (ec O x ψ w) + A.bz ψ (ec O x ψ w') := fun a w w' => by
    have e : a • w + w' = (a • ec O x ψ w + ec O x ψ w') ∘ x := by
      show _ = a • (ec O x ψ w ∘ x) + ec O x ψ w' ∘ x
      rw [(E w).2.1, (E w').2.1]
    rw [e, ← k _ (d1_lin a (E w).1 (E w').1)]
    exact (C _ (E w).1).2.1 a _ (E w').1
  have l0 : A.bz ψ (ec O x ψ 0) = 0 := by simpa using l 1 0 0
  let T : (Fin (r + 1) → ℂ_[p]) →ₗ[ℂ_[p]] (A.P → ℂ_[p]) := ⟨⟨fun w => A.bz ψ (ec O x ψ w), fun w w' => by simpa using l 1 w w'⟩, fun a w => by simpa [l0] using l a w 0⟩
  exact ⟨T, (Submodule.span_eq (LinearMap.ker T)).symm, k⟩
omit [Fact p.Prime] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem mem_of_isSurfaceMarking {g n : ℕ} {a b : Fin g → Q} {y : Fin (n + 1) → Q} (m : IsSurfaceMarking p O a b y) (k) : y k ∈ O := by
  obtain ⟨⟨-, -, z, e, -⟩, rl⟩ := m
  have i : ∀ j, Fin.append (Fin.append a b) (y ∘ .succ) j ∈ O := fun j => e j ▸ (z j).2
  have hy : ∀ j : Fin n, y j.succ ∈ O := fun j => by simpa using i (.natAdd _ j)
  have ha : ∀ j, a j ∈ O := fun j => by simpa using i (.castAdd _ (.castAdd _ j))
  have hb : ∀ j, b j ∈ O := fun j => by simpa only [Fin.append_left, Fin.append_right] using i (.castAdd _ (.natAdd _ j))
  refine Fin.cases ?_ hy k
  have h1 : rel a b ∈ O := O.list_prod_mem (List.forall_mem_ofFn_iff.2 fun j => mul_mem (mul_mem (mul_mem (ha j) (hb j)) (inv_mem (ha j))) (inv_mem (hb j)))
  have h2 : (List.ofFn fun j : Fin n => y j.succ).prod ∈ O := O.list_prod_mem (List.forall_mem_ofFn_iff.2 hy)
  rw [List.ofFn_succ, List.prod_cons] at rl
  exact (mul_mem_cancel_right h2).1 ((mul_mem_cancel_left h1).1 (rl ▸ O.one_mem))
theorem exists_torsion_character_of_holdsOffThinTorsionSet (ec' : CharactersCocyclesFromValues) (wa : RingLawsAndGerms) (cn : FreeLineConnected) (hp : p ≠ 2) (r1 : 1 ≤ r) (fr : Fr p O x) {R : CharacterSpace₂ p O → Prop} (h : HoldsOffThinTorsionSet R) : ∃ ζ, Tr ζ ∧ R ζ ∧ ζ.1 (x 0) ≠ 1 := by
  obtain ⟨δ, m, n, h⟩ := h
  obtain ⟨d, nt, -⟩ := cn p Q O r x hp r1 fr
  have m' := sub_mem ((wa p Q O r x hp r1 fr).1 (x 0)) (one_mem (AnalyticFunctionAlgebra₂ p O))
  obtain ⟨c, c0, c1⟩ := NormedField.exists_norm_lt_one ℂ_[p]
  obtain ⟨ψ, e⟩ := ((ec' p Q O r x hp r1 fr).1 fun _ => c + 1).1 fun _ => by simpa using c1
  by_contra k
  refine nt ⟨_, mul_mem m m', fun q => ?_, fun ζ t q => ?_⟩
  · rcases mul_eq_zero.1 (show (⟨δ, m⟩ * ⟨_, m'⟩ : AnalyticFunctionAlgebra₂ p O) = 0 from Subtype.ext q) with u | u
    · exact n (congrArg Subtype.val u)
    · have := congrFun (congrArg Subtype.val u) ψ
      have e' : ψ.1 (x 0) = c + 1 := congrFun e 0
      simp [e'] at this
      simp [this] at c0
  · have := mul_ne_zero_iff.1 q
    exact k ⟨ζ, t, h ζ t this.1, sub_ne_zero.1 this.2⟩
end
theorem mapOfEqualKernels_of (hP : ProPGrothendieck.HyperbolicCurves.CharactersCocyclesFromValues ∧ ProPGrothendieck.HyperbolicCurves.RingLawsAndGerms ∧ ProPGrothendieck.HyperbolicCurves.FX ∧ ProPGrothendieck.HyperbolicCurves.SmallGrowthVanishing ∧ ProPGrothendieck.HyperbolicCurves.FreeLineConnected ∧ ProPGrothendieck.HyperbolicCurves.TT ∧ ProPGrothendieck.HyperbolicCurves.SL ∧ ProPGrothendieck.HyperbolicCurves.RestrictionCompositionFormRules ∧ ProPGrothendieck.HyperbolicCurves.InfiniteZerosVanishing ∧ ProPGrothendieck.HyperbolicCurves.OrderOfZeroOfForms ∧ ProPGrothendieck.HyperbolicCurves.F1 ∧ ProPGrothendieck.HyperbolicCurves.F3 ∧ ProPGrothendieck.HyperbolicCurves.FZ ∧ ProPGrothendieck.HyperbolicCurves.ExistsUnramifiedContinuousMap ∧ ProPGrothendieck.HyperbolicCurves.GaloisActionAndLayers)
    (mk : ProPGrothendieck.HyperbolicCurves.MarkingStatement) (cw : ProPGrothendieck.HyperbolicCurves.KernelDimension) (pp : ProPGrothendieck.HyperbolicCurves.PP) (th : ProPGrothendieck.HyperbolicCurves.NonabelianMapGeometricIff) : ProPGrothendieck.HyperbolicCurves.MapOfEqualKernels := by
  obtain ⟨ec', wa, -, -, cn, -, -, co, -, -, -, -, fz, rp, ga⟩ := hP
  intro p _ X hp Q _ _ _ _ _ _ A P _ _ _ _ A₀ A₁ φ tg tg₀ cm cφ na cs H
  obtain ⟨t₁, B₁, J₁, π₁, mp₁⟩ := A₁
  obtain ⟨rfl, rfl, rfl, rfl⟩ : t₁ = A₀.t ∧ B₁ = A₀.B ∧ J₁ = A₀.J ∧ π₁ = φ ∘ A₀.π := cm
  set A₁ : Cu X Q := ⟨_, _, _, _, mp₁⟩
  obtain ⟨s₁, -, s₂, -, ne⟩ := na
  have na : A.CurveMapAuxCondition := by
    obtain ⟨u, hu, e⟩ := (ga p X hp Q A tg).1 (A₁.π s₁)
    obtain ⟨v, hv, f⟩ := (ga p X hp Q A tg).1 (A₁.π s₂)
    exact ⟨u, hu, v, hv, by rw [e, f]; exact ne⟩
  obtain ⟨K, rk⟩ : ∃ K : OpenSubgroup Q, A₁.HasRank₂ K.toSubgroup 2 := by
    obtain ⟨N, hN⟩ := mk p X hp Q A tg na cs
    obtain ⟨O, le, r, x, ch, r1, fr, h⟩ := H N
    obtain ⟨g, n, a, b, y, g3, gn, -, mc⟩ := hN O le r x ch r1 fr
    obtain ⟨ζ, ⟨m, tr⟩, eq, n1⟩ := exists_torsion_character_of_holdsOffThinTorsionSet ec' wa cn hp r1 fr h
    have p0 : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
    have : NeZero (p ^ m) := ⟨p0.ne'⟩
    have pr := (X.ep m).1.map_of_injective (algebraMap (Qb p) ℂ_[p]).injective
    have ex : ∀ k, ∃ e, e < p ^ m ∧ ζ.1 (y k) * (X.ζ m : ℂ_[p]) ^ e = 1 := fun k => by
      have o := tr _ (mem_of_isSurfaceMarking mc.1 k)
      obtain ⟨e, e1, e2⟩ := pr.eq_pow_of_pow_eq_one (ξ := (ζ.1 (y k))⁻¹) (by rw [inv_pow, o, inv_one])
      refine ⟨e, e1, (congrArg _ e2).trans (mul_inv_cancel₀ fun q => ?_)⟩
      rw [q, zero_pow p0.ne'] at o
      exact zero_ne_one o
    choose e he using ex
    have x0 : x 0 ∈ O := by obtain ⟨-, -, z, e, -⟩ := fr; rw [e]; exact (z 0).2
    have d := cw p X hp Q A O r x r1 fr g n a b y ζ m e tg ⟨fun u hu q => (ch (MulAut.conj q) (show Continuous fun u => q * u * q⁻¹ by fun_prop) u).2 hu⟩ mc ⟨m, tr⟩ ⟨_, x0, n1⟩ he
    have d' : ∑ k, e k ≤ p ^ m * (n + 1) := (Finset.sum_le_card_nsmul _ _ _ fun k _ => (he k).1.le).trans (by simp [mul_comm])
    have d2 : Module.finrank ℂ_[p] (A.Fi O x ζ.1) ≤ g + (n + 1) := Nat.le_of_mul_le_mul_left (by rw [d, mul_add]; omega) p0
    obtain ⟨T, kT, hT⟩ := exists_linearMap_form_of_cocycle ec' co hp A₁ r1 fr ζ.2.1
    have d3 := T.finrank_range_add_finrank_ker
    rw [kT, ← eq, Module.finrank_fin_fun] at d3
    obtain ⟨v, li⟩ := exists_linearIndependent_of_le_finrank (R := ℂ_[p]) (M := LinearMap.range T) (n := 2) (by omega)
    choose w hw using fun i => (v i).2
    obtain ⟨K, hK⟩ := d1_ker ⟨O, fr.1⟩ ζ.2.1 tr
    have E := fun w => (ec' p Q O r x hp r1 fr).2.2.2.1 _ w ζ.2.1
    have z := fun i => d1_mono (N := K.toSubgroup) (ψ' := 1) (fun u hu => (hK u hu).1) (E (w i)).1 fun u hu => (hK u hu).2.symm
    refine ⟨K.toOpenSubgroup, _, z, ?_⟩
    convert li.map' _ (LinearMap.range T).ker_subtype using 2 with i
    refine (((co p X hp _ _ _ Q _ mp₁ K.toOpenSubgroup).2 _ _ (z i)).1 ζ.1 _ (fun u hu => (hK u hu).2.symm) fun _ _ => rfl).trans ((hT _ (E _).1).trans ?_)
    rw [(E _).2.1, hw]
    all_goals rfl
  have kp : ∀ (U : OpenSubgroup Q) l, NodalCurveWithGroup.IsCharacterCocyclePair U.toSubgroup 1 l → A.bz 1 l = 0 → A₁.bz 1 l = 0 := fun U l z b => by
    obtain ⟨N, hN⟩ := pp p X hp Q A tg na cs
    obtain ⟨O, le, r, x, ch, r1, fr, δ, h1, h2, h3⟩ := H (N ⊓ U ⊓ K)
    obtain ⟨l', z', li⟩ := rk
    have i := hN O (fun u hu => (le hu).1.1) r x ch r1 fr A₁ ⟨l', fun i => d1_mono (fun u hu => (le hu).2) (z' i) fun _ _ => rfl, li⟩ ⟨δ, h1, h2, fun ζ a b => (h3 ζ a b).le⟩
    obtain ⟨T, kT, hT⟩ := exists_linearMap_form_of_cocycle ec' co hp A r1 fr (d1_zero O)
    obtain ⟨T₁, kT₁, hT₁⟩ := exists_linearMap_form_of_cocycle ec' co hp A₁ r1 fr (d1_zero O)
    have zl : NodalCurveWithGroup.IsCharacterCocyclePair O 1 l := d1_mono (fun u hu => (le hu).1.2) z fun _ _ => rfl
    rw [← kT, ← kT₁] at i
    exact (hT₁ l zl).trans (i ((hT l zl).symm.trans b))
  obtain ⟨M', C', k', g', j', i'⟩ := tg
  obtain ⟨M, C, k, g, j, i⟩ := tg₀
  obtain ⟨_, _, -⟩ := rp p X hp M C P k g
  have F : ∀ (U : OpenSubgroup Q) l, NodalCurveWithGroup.IsCharacterCocyclePair U.toSubgroup 1 l → (pl p φ U.toSubgroup (fun u => l u) ∈ HodgeTateWeightZeroPart p k _ ↔ A₁.bz 1 l = 0) := fun U l z =>
    fz p X hp _ _ _ P _ A₀.mp X M C k .refl g i (U.comap φ cφ) (l ∘ φ) (continuousHom_comp_of_map_mul z cφ.continuousOn (fun _ _ _ _ => map_mul φ _ _) fun _ h => h)
  obtain ⟨f, ⟨θ, h1, h2⟩, -⟩ := (th p X.Ω P Q M M' C C' k k' φ hp g g' cφ ⟨A₀.π s₁, A₀.π s₂, by rw [map_mul, map_mul]; exact ne⟩).1 ⟨fun U ψ m => by
    obtain ⟨l, z, rfl⟩ := th_ext.1 (th_fz m)
    exact (F U l z).2 (kp U l z ((fz p X hp _ _ _ Q _ A.mp X M' C' k' .refl g' i' U l z).1 m)), by
    obtain ⟨l, z, li⟩ := rk
    have := th_ext.2 ⟨l 0, z 0, rfl⟩
    exact ⟨K, _, this.1, this.2, fun m => li.ne_zero 0 ((F K _ (z 0)).1 m)⟩⟩
  refine ⟨θ, fun s hs => ?_⟩
  let s' : X.Au := (θ.restrictScalars ℚ_[p])⁻¹ * s * θ.restrictScalars ℚ_[p]
  have e : ∀ z, s (θ z) = θ (s' z) := fun z => (θ.apply_symm_apply _).symm
  have m : s' ∈ A.J := by
    rw [j']
    refine mem_pointwiseFixer_iff.2 fun z hz => θ.injective ?_
    have hs' : s ∈ X.PointwiseFixingSubgroup M := j ▸ hs
    rw [← e, h1 ⟨z, hz⟩]
    exact mem_pointwiseFixer_iff.1 hs' _ (f ⟨z, hz⟩).2
  obtain ⟨u, u1, u2⟩ := i s hs
  obtain ⟨u', v1, v2⟩ := i' s' m
  refine ⟨s', m, e, ?_⟩
  rw [← v2, ← h2 u u' fun z => ((u1 _).symm.trans (e z)).trans (congrArg θ (v1 z)), u2]
  rfl
end ProPGrothendieck.HyperbolicCurves
