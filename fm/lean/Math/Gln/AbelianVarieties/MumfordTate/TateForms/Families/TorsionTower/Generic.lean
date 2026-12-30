import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.LevelRingDerivations

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

def ovr (Φ : Raw K₀ n g) (K) (N : ℕ) : Subgroup (LevelRing Φ K N ≃+* LevelRing Φ K N) where
  carrier := {s | Over Φ K s}
  mul_mem' {a b} x y f hf := by
    change a (b f) = f
    rw [y f hf, x f hf]
  one_mem' _ _ := rfl
  inv_mem' {a} x f hf := by
    change a.symm f = f
    rw [RingEquiv.symm_apply_eq, x f hf]
theorem cast_mulVec {k N : ℕ} (U : Matrix (Fin k) (Fin k) ℤ) (m : Fin k → ℤ) :
    (fun i => ((U *ᵥ m) i : ZMod N)) = U.map (↑) *ᵥ fun i => (m i : ZMod N) := by
  ext i; simp [mulVec, dotProduct]

variable (h : Std Φ K l) (ν : ℕ)
include h
theorem map_zmod_eq_of_levelTable_eq {U V : Mx g ℤ} (e : ∀ m i, zs h ν (U *ᵥ m) i 0 = zs h ν (V *ᵥ m) i 0) :
    (U.map (↑) : Mx g (ZMod (l ^ ν))) = V.map (↑) := by
  obtain ⟨τ, hτ⟩ := h.fam.dom.2.1.1
  ext s t
  have k := congr_of_map_levelThetaJet_proportional h ν ((Pi.evalRingHom (fun _ : Φ.T => ℂ) ⟨τ, hτ⟩).comp (Subring.subtype _)) (a := 1)
    (m := U *ᵥ Pi.single t 1) (m' := V *ᵥ Pi.single t 1) (fun i => by rw [e, one_mul]) s
  simpa [mulVec, dotProduct, Pi.single_apply] using k
theorem levelRootOfUnity_pow_eq_pow_iff {a b : ℕ} : levelRootOfUnity₂ Φ K (l ^ ν) ^ a = levelRootOfUnity₂ Φ K (l ^ ν) ^ b ↔ (a : ZMod (l ^ ν)) = b := by
  rw [ZMod.natCast_eq_natCast_iff]
  have k := (isPrimitiveRoot_levelRootOfUnity h ν).eq_orderOf
  refine Iff.trans ?_ (iff_of_eq (congrArg (fun N => a ≡ b [MOD N]) k.symm))
  exact (isOfFinOrder_iff_pow_eq_one.2 ⟨_, Nat.pos_of_ne_zero (level_pow_ne_zero h ν), (isPrimitiveRoot_levelRootOfUnity h ν).1⟩).pow_eq_pow_iff_modEq
theorem finite_levelRing_aut_over : Finite (ovr Φ K (l ^ ν)) := by
  have := isDomain_of_le_analyticSubring h.fam (levelRing_le_analyticFunctionRing (K := K) (N := l ^ ν) h.fam)
  have : NeZero (l ^ ν) := ⟨level_pow_ne_zero h ν⟩
  let t : Set (LevelRing Φ K (l ^ ν)) := insert (levelRootOfUnity₂ Φ K (l ^ ν))
    (Set.range fun x : (Fin (g + g) → ZMod (l ^ ν)) × Φ.ι => zs h ν (fun s => (x.1 s).val) x.2 0)
  let R : Subring (LevelRing Φ K (l ^ ν)) := (RegK Φ K).comap (Subring.subtype _)
  refine aut_finite R t ((Set.finite_range _).insert _) ?_ fun x _ => ?_
  · refine eq_top_iff.2 fun f _ => ?_
    have ht : ∀ x ∈ t, x ∈ Subring.closure ((R : Set (LevelRing Φ K (l ^ ν))) ∪ t) := fun x k => Subring.subset_closure (Set.mem_union_right _ k)
    have hz := ht _ (Set.mem_insert _ _)
    refine levelRing_induction (P := fun f => f ∈ Subring.closure ((R : Set (LevelRing Φ K (l ^ ν))) ∪ t)) (fun f hf => Subring.subset_closure (Set.mem_union_left _ hf)) hz (fun m i => ?_)
      (fun _ _ => add_mem) (fun _ _ => mul_mem) f
    obtain ⟨e, he⟩ := (levelThetaJet_periodic h ν).2 (fun s => (m s : ZMod (l ^ ν)).val) m (by simp)
    change zs h ν m i 0 ∈ _
    rw [he]
    exact mul_mem (pow_mem hz _) (ht _ (Set.mem_insert_of_mem _ (Set.mem_range_self (fun s => (m s : ZMod (l ^ ν)), i))))
  · obtain ⟨P, hP, e⟩ := isIntegral_of_mem_levelRing h ν x.1 x.2
    let j : RegK Φ K →+* (RegK Φ K).comap (LevelRing Φ K (l ^ ν)).subtype :=
      (Subring.inclusion (regularRing_le_levelRing Φ K _)).codRestrict _ fun y => y.2
    refine ⟨P.map j, hP.map j, Subtype.ext ?_⟩
    change (LevelRing Φ K (l ^ ν)).subtype _ = 0
    rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
    exact e

theorem tow_gen : ∃ X : Tow Φ K (l ^ ν), X.S = LevelRing Φ K (l ^ ν) := by
  have := isDomain_of_le_analyticSubring h.fam (levelRing_le_analyticFunctionRing (K := K) (N := l ^ ν) h.fam)
  have : NeZero (l ^ ν) := ⟨level_pow_ne_zero h ν⟩
  have := finite_levelRing_aut_over h ν
  choose U e h1 h2 h3 using fun s : ovr Φ K (l ^ ν) => levelThetaJet_symplectic_similitude_law h ν s.1 s.2
  have fx : ∀ f : LevelRing Φ K (l ^ ν), (∀ σ ∈ ovr Φ K (l ^ ν), σ f = f) ↔ f.1 ∈ RegK Φ K := fun f =>
    ⟨mem_regular_of_isIntegral_of_fixed h (level_pow_ne_zero h ν) f (isIntegral_of_mem_levelRing h ν _ f.2), fun k s hs => hs f k⟩
  refine ⟨{ S := LevelRing Φ K (l ^ ν)
            an := fun f hf => levelRing_le_analyticFunctionRing h.fam hf
            le := regularRing_le_levelRing Φ K _
            int := isIntegral_of_mem_levelRing h ν
            baseDerivative_mem := fun β f hf => by
              obtain ⟨a, x, -⟩ := exists_levelRing_baseDeriv_equivariant h ν β ⟨f, hf⟩
              exact x ▸ a.2
            fibreDerivative_mem := thetaJet_mem_levelRing h ν
            rootOfUnity_mem₃ := rootOfUnity_mem_levelRing Φ K _
            G := ovr Φ K _
            fin := Fintype.ofFinite _
            fixed := fx
            r := ⟨⟨fun s => (U s).map (↑), ?_⟩, fun a b => ?_⟩
            χ := ⟨⟨fun s => e s, ?_⟩, fun a b => ?_⟩
            r_E := h3
            character_rootOfUnity := fun s => (h2 s).trans ((levelRootOfUnity_pow_eq_pow_iff h ν).2 (ZMod.natCast_zmod_val _).symm)
            law := fun s m m' k => ?_
            comm := fun s β f => ?_
            coeff_mem := fun odd => (odd h.invertsTwo.out).elim
            free := fun odd => (odd h.invertsTwo.out).elim
            sep := fun F _ _ φ => ⟨fun s hs k => ?_, fun φ' k => conj_hom _ φ φ' fun f hf => k f ((fx f).1 hf),
              fun m => ⟨exists_map_levelThetaJet_ne_zero h ν φ m, fun m' c k => congr_of_map_levelThetaJet_proportional h ν φ k⟩⟩ }, rfl⟩
  · rw [map_zmod_eq_of_levelTable_eq h ν (V := 1) fun m i => by rw [← h1, one_mulVec]; rfl]
    exact Matrix.map_one _ (by simp) (by simp)
  · exact (map_zmod_eq_of_levelTable_eq h ν (U := U (a * b)) (V := U a * U b) fun m i => by rw [← h1, ← mulVec_mulVec, ← h1, ← h1]; rfl).trans
      (Matrix.map_mul (f := Int.castRingHom _))
  · rw [(levelRootOfUnity_pow_eq_pow_iff h ν).1 ((h2 1).symm.trans (pow_one _).symm), Nat.cast_one]
  · change (e (a * b) : ZMod (l ^ ν)) = e a * e b
    rw [← Nat.cast_mul, ← levelRootOfUnity_pow_eq_pow_iff h ν, ← h2, pow_mul, ← h2, ← map_pow, ← h2]; rfl
  · obtain ⟨a, ha⟩ := (levelThetaJet_periodic h ν).2 m' (U s *ᵥ m) (congrFun (k.trans (cast_mulVec _ _).symm))
    exact ⟨a, fun i α => (h1 s m i α).trans (ha i α)⟩
  · obtain ⟨a, x, y⟩ := exists_levelRing_baseDeriv_equivariant h ν β f
    rw [← y s s.2]
    exact congrArg (fun z => (s.1 z).1) (Subtype.ext x.symm)
  · have one : ∀ a : ℕ, φ (levelRootOfUnity₂ Φ K _ ^ a) = 1 → levelRootOfUnity₂ Φ K (l ^ ν) ^ a = 1 := fun a =>
      root_one φ (isUnit_level_levelRing h ν) (by rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_levelRootOfUnity h ν).1, one_pow])
    refine levelRing_aut_eq_one_of_fixes_generators s hs ?_ fun m i => ?_
    · obtain ⟨N', hN⟩ := Nat.exists_eq_succ_of_ne_zero (level_pow_ne_zero h ν)
      have z1 : levelRootOfUnity₂ Φ K (l ^ ν) ^ N' * levelRootOfUnity₂ Φ K (l ^ ν) = 1 := by rw [← pow_succ, ← Nat.succ_eq_add_one, ← hN, (isPrimitiveRoot_levelRootOfUnity h ν).1]
      have := one (N' + e ⟨s, hs⟩) (by rw [pow_add, ← h2, map_mul, k, ← map_mul, z1, map_one])
      rw [pow_add, ← h2] at this
      linear_combination levelRootOfUnity₂ Φ K (l ^ ν) * this - s (levelRootOfUnity₂ Φ K (l ^ ν)) * z1
    · obtain ⟨a, ha⟩ := (levelThetaJet_periodic h ν).2 m (U ⟨s, hs⟩ *ᵥ m)
        (congr_of_map_levelThetaJet_proportional h ν φ (a := 1) fun i => by rw [← h1, k, one_mul])
      obtain ⟨j, hj⟩ := exists_map_levelThetaJet_ne_zero h ν φ m
      have := k (zs h ν m j 0)
      rw [h1 ⟨s, hs⟩, ha, map_mul] at this
      change s (zs h ν m i 0) = zs h ν m i 0
      rw [h1 ⟨s, hs⟩, ha, one a ((mul_eq_right₀ hj).1 this), one_mul]

omit h in
theorem genericTower_holds : GenericTorsionTowerProperty := fun _ _ _ _ _ _ _ a b c _ ν => tow_gen ⟨a, b, c⟩ ν

end MumfordTateTateForms.LG
