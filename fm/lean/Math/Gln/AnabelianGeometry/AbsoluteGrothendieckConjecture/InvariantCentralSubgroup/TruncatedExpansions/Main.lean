import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.TruncatedExpansions.LevelRepresentation

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime]

section
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A B : G} {x : X → G} {c : FreeGroup X}

theorem eq_one_of_forall_level_rep_eq_one [T2Space G] [TotallyDisconnectedSpace G] (hPsi : FilteredAlgebraMapExists l) (hNil : PGroupEmbedsUnipotentUnits l)
    (hP : ProP l G) (h : IsHNNPresentation l A B x c) (D : (n : ℕ) → LevelRepresentationData l A B x c n) (g : G)
    (hg : g ∈ Der G) (h1 : ∀ n : ℕ, ((D n).ρ g : (D n).S) = 1) : g = 1 := by
  by_contra hne
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g)) (fun h0 => hne (Set.mem_singleton_iff.1 h0).symm)
  have hn : N.toSubgroup.Normal := N.isNormal'
  have ho : IsOpen (N.toSubgroup : Set G) := N.isOpen'
  obtain ⟨a, ha⟩ := hP N.toSubgroup ho hn
  have hc : Nat.card (G ⧸ N.toSubgroup) = l ^ a := ha
  have hf : Finite (G ⧸ N.toSubgroup) := Nat.finite_of_card_ne_zero
    (by rw [hc]; exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero)
  obtain ⟨S, _, _, I, M, q, hF, hi, hu⟩ := hNil (G ⧸ N.toSubgroup) (IsPGroup.of_card hc)
  have hd := QuotientGroup.discreteTopology ho
  let q' : G →* Sˣ := q.comp (QuotientGroup.mk' N.toSubgroup)
  have hl : IsLocallyConstant q' :=
    (IsLocallyConstant.of_discrete q).comp_continuous QuotientGroup.continuous_mk
  obtain ⟨ψ, hψ, hJ⟩ := hPsi X S I M (q' A) (q' B) (fun i : X => q' (x i)) hF (hu _) (hu _)
    fun _ => hu _
  have e := fb2_key2 l (D M) h q' hl (fun i => unipotent_unit_pow_pow_eq_one l hF (hu _) (Nat.le_succ M)) ψ hψ
    (fun t ht => filt_eq_zero_of_mem_of_le l hF le_rfl (hJ M t ht)) g hg 1 (by rw [h1, map_one])
  rw [map_one] at e
  have e1 : q (QuotientGroup.mk' N.toSubgroup g) = q 1 := by
    rw [map_one]; exact Units.ext e
  have e2 : g ∈ N.toSubgroup := (QuotientGroup.eq_one_iff g).1 (hi e1)
  exact hN e2 rfl

theorem level_rep_conj_eq_of_sub_one_mem {n : ℕ} (D : LevelRepresentationData l A B x c (n + 1)) (g y : G)
    (hg : (D.ρ g : D.S) - 1 ∈ D.I n) : D.ρ (y * g * y⁻¹) = D.ρ g := by
  have h1 := filt_eq_zero_of_mem_of_le l D.filt (Nat.add_comm 1 n).ge (D.filt.2.2.1 1 n _ (D.uni y) _ hg)
  have h2 := filt_eq_zero_of_mem_of_le l D.filt le_rfl (D.filt.2.2.1 n 1 _ hg _ (D.uni y))
  rw [map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul]
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, ← sub_eq_zero]
  have e : (D.ρ y : D.S) * D.ρ g - D.ρ g * D.ρ y =
      ((D.ρ y : D.S) - 1) * ((D.ρ g : D.S) - 1) - ((D.ρ g : D.S) - 1) * ((D.ρ y : D.S) - 1) := by
    noncomm_ring
  rw [e, h1, h2, sub_self]
end

theorem TauH_of (hSig : TwistSubOneRaisesOrder l) (hDel : GroupLikeDeformedCoproduct l) (hPsi : FilteredAlgebraMapExists l)
    (hPsi2 : FilteredAlgebraMapsAgree l) (hNil : PGroupEmbedsUnipotentUnits l) : TruncatedExpansionsOfPresentation l := by
  intro G _ _ _ _ _ _ X _ A B x c hP h
  have D : (n : ℕ) → LevelRepresentationData l A B x c n := fun n => Classical.choice (nonempty_levelRepresentationData l hSig h n)
  have hex : ∀ (n : ℕ) (g : G), ∃ u : T l (Option (X × ℕ)), g ∈ Der G →
      u ∈ Gam l (D n).w ∧ ((D n).ρ g : (D n).S) = (D n).L u := by
    intro n g
    by_cases hg : g ∈ Der G
    · obtain ⟨u, hu, e, -⟩ := fb2_key l (D n) h (D n).ρ (D n).lc
        (fun i => unipotent_unit_pow_pow_eq_one l (D n).filt ((D n).uni _) (Nat.le_succ n)) (D n).L (D n).eq g hg
      exact ⟨u, fun _ => ⟨hu, e⟩⟩
    · exact ⟨1, fun h0 => absurd h0 hg⟩
  choose τ hτ using hex
  have hone : ∀ n : ℕ, ∀ g ∈ Der G, τ n g - 1 ∈ J l wtY n ↔ ((D n).ρ g : (D n).S) = 1 := by
    intro n g hg
    rw [levelRepresentationData_sub_mem_iff_eq l (D n), ← (hτ n g hg).2, map_one]
  have hcmp : ∀ m n : ℕ, m ≤ n → ∀ g ∈ Der G, τ n g - τ m g ∈ J l wtY m := by
    intro m n hmn g hg
    have e := fb2_key2 l (D n) h (D m).ρ (D m).lc
      (fun i => unipotent_unit_pow_pow_eq_one l (D m).filt ((D m).uni _) (hmn.trans (Nat.le_succ n))) (D m).L (D m).eq
      (fun t ht => ((D m).ker t).2 (orderFiltration_antitone₂ l wtY hmn ht)) g hg _ (hτ n g hg).2
    exact (levelRepresentationData_sub_mem_iff_eq l (D m) _ _).2 (e.symm.trans (hτ m g hg).2)
  have hup : ∀ n : ℕ, ∀ g ∈ Der G, τ n g - 1 ∈ J l wtY n → τ (n + 1) g - 1 ∈ J l wtY n := by
    intro n g hg h1
    have h2 := add_mem (hcmp n (n + 1) (Nat.le_succ n) g hg) h1
    rwa [sub_add_sub_cancel] at h2
  refine ⟨τ, ⟨fun n g hg => ?_, fun n g hg k hk => ?_, hcmp, fun n => ?_, fun g hg h1 => ?_,
    fun n g hg h1 y => ?_, fun φ hφ n g hg h1 => ?_, fun φ hφ htr n g hg h1 => ?_, fun n => ?_⟩⟩
  · exact sub_one_mem_J_of_mem_gam l _ (hSig X _ (D n).hC) _ (hτ n g hg).1
  · rw [levelRepresentationData_sub_mem_iff_eq l (D n), map_mul, ← (hτ n g hg).2, ← (hτ n k hk).2,
      ← (hτ n _ (mul_mem hg hk)).2, map_mul, Units.val_mul]
  · have e : {g : G | g ∈ Der G ∧ τ n g - 1 ∈ J l wtY n} =
        (Der G : Set G) ∩ {g : G | ((D n).ρ g : (D n).S) = 1} :=
      Set.ext fun g => and_congr_right fun hg => hone n g hg
    rw [e]
    exact (Subgroup.isClosed_topologicalClosure _).inter
      (((D n).lc.comp Units.val).isClosed_fiber 1)
  · exact eq_one_of_forall_level_rep_eq_one l hPsi hNil hP h D g hg fun n => (hone n g hg).1 (h1 n)
  · have h2 := (D (n + 1)).MapsFiltrationInto n _ (hup n g hg h1)
    rw [map_sub, map_one, ← (hτ _ g hg).2] at h2
    rw [levelRepresentationData_sub_mem_iff_eq l (D (n + 1)), ← (hτ _ g hg).2, ← (hτ _ _ (conj_mem_der y g hg)).2,
      level_rep_conj_eq_of_sub_one_mem l (D (n + 1)) g y h2]
  · obtain ⟨ψ, -, h0, hψ⟩ := exists_algHom_psiEq_of_continuous_endomorphism l hPsi (D n) h φ hφ
    have h2 := h0 _ h1
    rw [map_sub, map_one, sub_eq_zero] at h2
    rw [hone n _ (map_mem_der_of_continuous φ hφ g hg), hψ g hg _ (hτ n g hg).2, h2]
  · obtain ⟨ψ, hq, -, hψ⟩ := exists_algHom_psiEq_of_continuous_endomorphism l hPsi (D (n + 1)) h φ hφ
    have ht := rep_map_sub_rep_mem_filtration_two l (D (n + 1)).filt (D (n + 1)).ρ (D (n + 1)).lc (D (n + 1)).uni φ htr
    have h2 := filt_eq_zero_of_mem_of_le l (D (n + 1)).filt le_rfl (hPsi2 X _ _ _ _ _ _ _ _ _ _ _ (D (n + 1)).filt
      ((D (n + 1)).uni A) ((D (n + 1)).uni B) (fun i => (D (n + 1)).uni (x i))
      ((D (n + 1)).uni (φ A)) (ht B) (fun i => ht (x i)) (ht A) (D (n + 1)).eq hq n _
      (hup n g hg h1))
    rw [map_sub, map_sub, map_one, map_one, sub_sub_sub_cancel_right, sub_eq_zero] at h2
    rw [levelRepresentationData_sub_mem_iff_eq l (D (n + 1)), ← (hτ _ _ (map_mem_der_of_continuous φ hφ g hg)).2,
      hψ g hg _ (hτ _ g hg).2, h2]
  · obtain ⟨Δ, h1, h2⟩ := hDel X _ (D n).hC
    exact ⟨Δ, h1, fun g hg => h2 _ (hτ n g hg).1⟩

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
