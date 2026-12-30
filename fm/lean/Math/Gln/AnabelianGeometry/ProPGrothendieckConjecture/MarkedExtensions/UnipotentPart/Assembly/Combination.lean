import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.CharacterLifting

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter MvPowerSeries
open scoped MvPowerSeries.WithPiTopology Pointwise
theorem co_of (r0 : R0) (fe : UniversalCharacterExists) (sg : SpansForUniversalCharacter) (hs : HS) (si : CommutatorSpansCohomology) (nl : NextLayerExists) (st : ST) (c6 : C6) : LayersAreCofinal := by
  intro p hp E _ _ _ W h2 ax L T bg i0 U
  choose n n1 nx i h1 h3 using fun A : {A : ProfiniteLayer W // A.SpanningInductionStatement T} => st p E W h2 ax A.1 T bg A.2
  let A : ℕ → {A : ProfiniteLayer W // A.SpanningInductionStatement T} := fun k => Nat.rec ⟨L, i0⟩ (fun _ A => ⟨nx A, h3 A⟩) k
  have le : ∀ m k, ∃ t, (A k).1.IsLayerInclusion (A (m + k)).1 t ∧ ∀ x s, (p : ℤ_[p]) ^ m ∣ ((A k).1.l (t x)).toAdd s := fun m => by
    induction m with
    | zero => exact fun k => by rw [Nat.zero_add]; exact ⟨.id _, fun _ => rfl, by simp⟩
    | succ m ih =>
      intro k
      obtain ⟨t, a, b⟩ := ih (k + 1)
      rw [Nat.add_right_comm]
      refine ⟨(i (A k)).comp t, fun x => ((h1 (A k)).1 _).trans (a x), fun x s => ?_⟩
      choose y e using b x
      obtain ⟨w, f⟩ := (nx (A k)).onto (ofAdd y)
      have := ((nl p E W h2 ax _).2 _ _ (h1 (A k)).1).2.1 ((w ^ p ^ m)⁻¹ * t x) (by
        rw [map_mul, map_inv, map_pow, f, inv_mul_eq_one]
        exact toAdd.injective (funext fun s => (show toAdd (ofAdd y ^ p ^ m) s = p ^ m * y s by simp).trans (e s).symm))
      rw [map_mul, map_mul, map_inv, map_inv, map_pow, map_pow, inv_mul_eq_one] at this
      show _ ∣ ((A k).1.l (i (A k) (t x))).toAdd s
      rw [← this]
      simpa [pow_succ] using mul_dvd_mul_left ((p : ℤ_[p]) ^ m) ((dvd_pow_self _ (Nat.one_le_iff_ne_zero.1 (n1 _))).trans (((h1 (A k)).2 _).1 ⟨w, rfl⟩ s))
  let R := ⋂ k, Set.range (A k).1.j
  have up : ∀ k m t x, (A k).1.IsLayerInclusion (A m).1 t → (A k).1.j x ∈ R → ∃ y, t y = x := fun k m t x a b => (Set.mem_iInter.1 b m).imp fun y e => (A k).1.inj ((a y).trans e)
  have l1 : ∀ k x, (A k).1.j x ∈ R → (A k).1.l x = 1 := fun k x b => funext fun s => PadicInt.ext_of_toZModPow.1 fun m => by
    obtain ⟨t, a, c⟩ := le m k
    obtain ⟨y, rfl⟩ := up _ _ t x a b
    exact ((PadicInt.ker_toZModPow m).ge (Ideal.mem_span_singleton.2 (c y s))).trans (map_zero _).symm
  have l2 : ∀ k x, (A k).1.j x ∈ R → ∀ l : (A k).1.O →ₜ* Multiplicative ℤ_[p], l x = 1 := fun k x b => by
    obtain ⟨o, oi⟩ := r0.1 p
    obtain ⟨Φ⟩ := (fe p E W h2 ax (A k).1).2 o oi
    obtain ⟨N0, m0⟩ := bg.1
    obtain ⟨N, m, -, fx⟩ := (hs p E W h2 ax (A k).1 1 (IsLocallyConstant.const 1)).2.1 T bg N0 m0
    obtain ⟨no, m', -⟩ := bg.2 N m
    have fx' : (A k).1.FixesCocycles _ 1 := fun u a => fx u (Subgroup.topologicalClosure_minimal _ (sup_le (Subgroup.commutator_le.2 fun x a y b => by
      rw [commutatorElement_def]; exact mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)) ((Subgroup.closure_le (k := (· ^ p) '' N) N).2 fun _ ⟨y, a, e⟩ => e ▸ N.pow_mem a p)) no.2.1 a)
    obtain ⟨f, f0, h⟩ := (sg p E W h2 ax _ o Φ _ 1 fx' ((A k).2.2 _ m' fx') ⟨0, fun _ _ => rfl⟩).2
    refine c6 p E W h2 ax _ o Φ x f f0 fun a z tp a0 zc => ?_
    obtain ⟨ch, ne, sa⟩ := h a tp a0 _ rfl
    obtain ⟨t, c, d⟩ := le ch.choose k
    obtain ⟨y, rfl⟩ := up _ _ t x c b
    exact ((nl p E W h2 ax _).2 _ t c).2.2.2 N _ no.1 fx ch ne (si p E W h2 ax _ N _ no fx ch sa) (fun x => ch.choose_spec _ (d x)) (a ∘ z) ⟨tp.1.comp zc.1, fun u v => by simp [zc.2]⟩ y (l1 _ y (c y ▸ b))
  obtain ⟨V, v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one U.isOpen U.one_mem
  obtain ⟨k, s⟩ := CompatibilityTheory.exists_subset_nhds_of_isCompact (V := fun k => Set.range (A k).1.j) (U := R * V) (Antitone.directed_ge (antitone_nat_of_succ_le fun k _ ⟨x, e⟩ => ⟨_, ((h1 (A k)).1 x).trans e⟩))
    (fun k => isCompact_range (A k).1.j.continuous) fun x a => V.isOpen.mul_left.mem_nhds ⟨x, a, 1, V.one_mem, mul_one x⟩
  refine ⟨(A k).1, (A k).2.1, fun x => v ?_⟩
  have d := (finite_quotients_auxiliary_lemma_holds p _ (A k).1.S.pro (V.toSubgroup.comap (A k).1.j.toMonoidHom)).1 fun l c h => MonoidHom.ext fun x => by
    obtain ⟨r, a, u, b, e⟩ := s ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := Set.mem_iInter.1 a k
    obtain ⟨l', f⟩ := exists_padic_lift_character_zmod surfaceGroupBasicProperties_holds (A k).1.S l c
    have := h (y⁻¹ * x) (show (A k).1.j _ ∈ V by rwa [map_mul, map_inv, ← e, inv_mul_cancel_left])
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this ▸ (f y).symm.trans (by rw [l2 k y a]; exact map_zero _)
  exact (V.isClosed.preimage (A k).1.j.continuous).closure_subset (d x)
end ProPGrothendieck.MarkedExtensions₂.B
