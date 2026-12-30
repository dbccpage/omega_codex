import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.DeepLevelWeights
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.CentralCocycleGluing
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.GenusZero
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.FreeProPSchreier

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ ProPGrothendieck.SO.M Multiplicative
variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
theorem cyc_one_eq_bot {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T1Space R] : Cyc (1 : R) = ⊥ :=
  le_antisymm (Subgroup.topologicalClosure_minimal _ (by simp) (by simp)) bot_le
theorem eq_one_of_sq_eq_one_of_proP (p2 : p ≠ 2) (hP : ProP p F) {x : F} (h : x ^ 2 = 1) : x = 1 := by
  by_contra n
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := F) (U := {x}ᶜ) isOpen_compl_singleton (by simpa using Ne.symm n)
  obtain ⟨e, he⟩ := hP N.toSubgroup N.isOpen' inferInstance
  have : Finite (F ⧸ N.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  have a : (x : F ⧸ N.toSubgroup) ^ 2 = 1 := by rw [← QuotientGroup.mk_pow, h]; rfl
  have b : (x : F ⧸ N.toSubgroup) ^ p ^ e = 1 := by rw [← he, Subgroup.index_eq_card]; exact pow_card_eq_one'
  have c : Nat.gcd 2 (p ^ e) = 1 := Nat.Coprime.pow_right e ((Nat.coprime_primes Nat.prime_two hp.out).2 (Ne.symm p2))
  have d := pow_gcd_eq_one.2 ⟨a, b⟩
  rw [c, pow_one] at d
  exact hN ((QuotientGroup.eq_one_iff x).1 d) rfl
variable {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
theorem exists_notMem_cuspGroup (p2 : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β x) (c : Fin n) : ∃ t, t ∉ Cyc (x c) := by
  by_cases h : 2 ≤ n
  · obtain ⟨c', hc⟩ : ∃ c' : Fin n, c' ≠ c := by
      by_cases o : c.1 = 0
      · exact ⟨⟨1, h⟩, fun e => by simpa [o] using (congrArg Fin.val e).symm⟩
      · exact ⟨⟨0, hM.1⟩, fun e => o (congrArg Fin.val e).symm⟩
    refine ⟨x c', fun m => not_conjCyc_cusp_of_ne p p2 hM c c' hc.symm ⟨1, ?_⟩⟩
    have l : Cyc (x c') ≤ Cyc (x c) := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 m) (Subgroup.isClosed_topologicalClosure _)
    simpa using le_antisymm l ((grp_cusp_max p p2 hP hM c').2 _ l)
  · have g1 : 0 < g := by have := hM.2.1; omega
    obtain ⟨T, ⟨hT, ha, -, hx⟩, -⟩ := hM.2.2.2 (Multiplicative (ZMod p)) (grp_zmod_pgroup p) (fun i => if i.1 = 0 then ofAdd 1 else 1) (fun _ => 1) (fun _ => 1) (by simp [CuspedSurfaceGroupWeights.rel])
    refine ⟨α ⟨0, g1⟩, fun m => ?_⟩
    have := map_mem_cyc_map₃ T hT.continuous m
    rw [hx, ha] at this
    rw [cyc_one_eq_bot, Subgroup.mem_bot] at this
    simp at this
theorem inv_conj_mem_cyc_of_mem_cyc_conj {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R] {s x u : R} (m : u ∈ Cyc (s * x * s⁻¹)) : s⁻¹ * u * s ∈ Cyc x := by
  have := map_mem_cyc_map₃ (MulAut.conj s⁻¹).toMonoidHom (show Continuous fun y => s⁻¹ * y * s⁻¹⁻¹ by fun_prop) m
  simpa [mul_assoc] using this
theorem exists_character_single_cusp (hM : MarkSys p α β x) (a b : Fin n) (ab : a ≠ b) : ∃ f : F →* Multiplicative ℤ_[p], Continuous f ∧ f (x a) = ofAdd 1 ∧ ∀ e, e ≠ a → e ≠ b → f (x e) = 1 := by
  classical
  obtain ⟨f, c, -, -, h⟩ := SurfaceGroupDouble.dbl_markLim p α β x hM (Multiplicative ℤ_[p]) proP_multiplicative_padicInt₃ (fun _ => 1) (fun _ => 1) (fun e => if e = a then ofAdd 1 else if e = b then (ofAdd 1)⁻¹ else 1) (by
    have : ∏ e, (if e = a then ofAdd (1 : ℤ_[p]) else if e = b then (ofAdd 1)⁻¹ else 1) = 1 := by
      rw [Finset.prod_eq_mul a b ab (fun c _ h => by rw [if_neg h.1, if_neg h.2]) (fun h => (h (Finset.mem_univ _)).elim) (fun h => (h (Finset.mem_univ _)).elim), if_pos rfl, if_neg ab.symm, if_pos rfl, mul_inv_cancel]
    simp [CuspedSurfaceGroupWeights.rel, List.prod_ofFn, this])
  exact ⟨f, c, by rw [h, if_pos rfl], fun e ea eb => by rw [h, if_neg ea, if_neg eb]⟩
theorem exists_four_cosets_cusp_group (p2 : p ≠ 2) (hP : ProP p F) (hM : MarkSys p α β x) (c : Fin n) : ∃ τ : Fin 4 → F, ∀ i j, i ≠ j → (τ j)⁻¹ * τ i ∉ Cyc (x c) := by
  obtain ⟨t, ht⟩ := exists_notMem_cuspGroup p2 hP hM c
  have x1 := (grp_cusp_max p p2 hP hM c).1
  have xm : ∀ k : ℕ, x c ^ k ∈ Cyc (x c) := fun k => pow_mem (grp_self _) k
  have b1 : ∀ k : ℕ, x c ^ k * t ∉ Cyc (x c) := fun k m => ht (by simpa using mul_mem (inv_mem (xm k)) m)
  have b2 : ∀ d ∈ Cyc (x c), d ≠ 1 → t⁻¹ * d * t ∉ Cyc (x c) := fun d m n o =>
    ht (by simpa using (cusp_malnormal₂ p (SurfaceGroupDouble.dbl_main p) p2 hP hM c c t⁻¹ d n m (by simpa using o)).2)
  have b3 : ∀ e e' : Fin 3, e ≠ e' → (x c ^ e'.1)⁻¹ * x c ^ e.1 ≠ 1 := fun e e' ne o => by
    have o' : x c ^ ((e.1 : ℤ) - e'.1) = 1 := by rw [zpow_sub, zpow_natCast, zpow_natCast, ← o]; exact (Commute.pow_pow_self (x c) _ _).inv_right.eq
    have h1 := e.2
    have h2 := e'.2
    have h3 : e.1 ≠ e'.1 := fun h => ne (Fin.ext h)
    obtain h | h | h | h : (e.1 : ℤ) - e'.1 = 1 ∨ (e.1 : ℤ) - e'.1 = 2 ∨ (e.1 : ℤ) - e'.1 = -1 ∨ (e.1 : ℤ) - e'.1 = -2 := by omega
    · exact x1 (by simpa [h] using o')
    · exact x1 (eq_one_of_sq_eq_one_of_proP p2 hP (by rw [h] at o'; exact_mod_cast o'))
    · exact x1 (by simpa [h] using o')
    · exact x1 (eq_one_of_sq_eq_one_of_proP p2 hP (by rw [h, zpow_neg, inv_eq_one] at o'; exact_mod_cast o'))
  refine ⟨Fin.cons 1 fun e : Fin 3 => x c ^ e.1 * t, fun i j => ?_⟩
  refine Fin.cases ?_ (fun e => ?_) i <;> refine Fin.cases ?_ (fun e' => ?_) j
  · exact fun h => (h rfl).elim
  · exact fun _ m => b1 e'.1 (by simpa using inv_mem m)
  · exact fun _ m => b1 e.1 (by simpa using m)
  · intro ne m
    refine b2 _ (mul_mem (inv_mem (xm e'.1)) (xm e.1)) (b3 e e' fun h => ne (congrArg Fin.succ h)) ?_
    simpa [mul_assoc] using m
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
