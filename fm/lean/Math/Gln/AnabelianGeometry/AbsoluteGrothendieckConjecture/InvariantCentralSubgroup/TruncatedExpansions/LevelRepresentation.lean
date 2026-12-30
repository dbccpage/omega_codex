import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.TruncatedExpansions.UnipotentUnits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.TruncatedExpansions.TruncatedFreeAlgebra
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InvariantCentralSubgroup.TruncatedExpansions.EndomorphismMonoid

namespace AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (l : ℕ) [Fact l.Prime]
variable {G X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

structure LevelRepresentationData (A B : G) (x : X → G) (c : FreeGroup X) (n : ℕ) where
  w : FreeMonoid X
  S : Type
  [ring : Ring S]
  [alg : Algebra (ZMod l) S]
  I : ℕ → Submodule (ZMod l) S
  L : T l (Option (X × ℕ)) →ₐ[ZMod l] S
  ρ : G →* Sˣ
  hw : ∀ (P : Type) [Group P] (ξ : X → P), (∀ i : X, ξ i ^ l ^ (n + 1) = 1) →
    FreeMonoid.lift ξ w = FreeGroup.lift ξ c
  hC : FreeMonoid.lift (oneAddGenerator l) w - 1 ∈ J l wtY 2
  filt : Filt l I n
  ker : ∀ t : T l (Option (X × ℕ)), L t = 0 ↔ t ∈ J l wtY n
  MapsFiltrationInto : ∀ k : ℕ, ∀ t ∈ J l (wtY (X := X)) k, L t ∈ I k
  lc : IsLocallyConstant ρ
  uni : ∀ g : G, (ρ g : S) - 1 ∈ I 1
  eq : PsiEq l (ρ A) (ρ B) (fun i : X => ρ (x i)) L

attribute [instance] LevelRepresentationData.ring LevelRepresentationData.alg

variable {A B : G} {x : X → G} {c : FreeGroup X} {n : ℕ}

theorem nonempty_levelRepresentationData [Finite X] (hSig : TwistSubOneRaisesOrder l) (h : IsHNNPresentation l A B x c) (n : ℕ) :
    Nonempty (LevelRepresentationData l A B x c n) := by
  obtain ⟨w, hw⟩ := exists_freeMonoid_word_lift_eq_of_pow_eq_one (l ^ (n + 1))
    (Nat.pos_of_ne_zero (pow_ne_zero _ (Fact.out : l.Prime).ne_zero)) c
  have hC := lift_oneX_sub_one_mem_J_two l c h.1 n w hw
  obtain ⟨S, _, _, _, I, L, s, hF, hk, hLI, hs, hc⟩ :=
    exists_filtered_algebra_intertwining_endomorphism l wtY n wt_wtY (sig l w) (hSig X w hC)
  have hL1 : ∀ t : T l (Option (X × ℕ)), t - 1 ∈ J l wtY 1 → L t - 1 ∈ I 1 := by
    intro t ht
    have h1 := hLI 1 _ ht
    rwa [map_sub, map_one] at h1
  have hU : ∀ s : S, s - 1 ∈ I 1 → ∃ u : filtrationUnipotentUnits l hF, ((u : Sˣ) : S) = s := by
    intro s hs
    obtain ⟨u, rfl⟩ := filt_isUnit_of_sub_one_mem l hF hs
    exact ⟨⟨u, hs⟩, rfl⟩
  obtain ⟨α, hα⟩ := hU s hs
  obtain ⟨β, hβ⟩ := hU _ (hL1 _ (oneB_sub_one_mem_J l))
  choose ξ hξ using fun i : X => hU _ (hL1 _ (oneX_sub_one_mem_J l i))
  have hv : ∀ v : FreeMonoid X, (((FreeMonoid.lift ξ v : filtrationUnipotentUnits l hF) : Sˣ) : S) =
      L (FreeMonoid.lift (oneAddGenerator l) v) := by
    intro v
    induction v using FreeMonoid.inductionOn with
    | one => simp
    | of i => exact hξ i
    | mul a b ha hb =>
      rw [map_mul, map_mul, map_mul, Subgroup.coe_mul, Units.val_mul, ha, hb]
  have hrel : α * β * α⁻¹ = FreeGroup.lift ξ c * β := by
    rw [← hw _ ξ fun i => Subtype.ext (unipotent_unit_pow_pow_eq_one l hF (ξ i).2 (Nat.le_succ n)),
      mul_inv_eq_iff_eq_mul]
    refine Subtype.ext (Units.ext ?_)
    simp only [Subgroup.coe_mul, Units.val_mul]
    rw [hα, hβ, hv, hc, sig_oneB, map_mul]
  obtain ⟨t, ht, hA, hB, hx⟩ := h.2.2.2 (filtrationUnipotentUnits l hF) (isPGroup_filtrationUnipotentUnits l hF) α β ξ hrel
  refine ⟨{ w := w, S := S, I := I, L := L, ρ := (filtrationUnipotentUnits l hF).subtype.comp t, hw := hw, hC := hC
            filt := hF, ker := hk, MapsFiltrationInto := hLI, lc := ht.comp Subtype.val, uni := fun g => (t g).2
            eq := ⟨?_, fun i => ?_, fun i j => ?_⟩ }⟩
  · change _ = ((t B : Sˣ) : S)
    rw [hB, hβ]
  · change _ = ((t (x i) : Sˣ) : S)
    rw [hx, hξ]
  · change _ = ((t A : Sˣ) : S) * _ * (((t A : Sˣ)⁻¹ : Sˣ) : S) - _
    have e := hc (FreeAlgebra.ι (ZMod l) (some (i, j)))
    rw [← hα] at e
    rw [hA, e, Units.mul_inv_cancel_right, sig_generator_some, map_add, add_sub_cancel_left]

theorem levelRepresentationData_conj_eq_lift_mul (D : LevelRepresentationData l A B x c n) (h : IsHNNPresentation l A B x c) {P : Type} [Group P] (q : G →* P)
    (hq : ∀ i : X, q (x i) ^ l ^ (n + 1) = 1) :
    q A * q B * (q A)⁻¹ = FreeMonoid.lift (fun i : X => q (x i)) D.w * q B := by
  rw [D.hw _ _ hq, ← map_freeGroup_lift₂, ← map_mul q (FreeGroup.lift x c), ← h.2.1, map_mul, map_mul,
    map_inv]

theorem fb2_key (D : LevelRepresentationData l A B x c n) (h : IsHNNPresentation l A B x c) {S : Type} [Ring S]
    [Algebra (ZMod l) S] (q : G →* Sˣ) (hl : IsLocallyConstant q)
    (hq : ∀ i : X, q (x i) ^ l ^ (n + 1) = 1) (ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S)
    (hψ : PsiEq l (q A) (q B) (fun i : X => q (x i)) ψ) :
    ∀ g ∈ Der G, ∃ u ∈ Gam l D.w, (D.ρ g : D.S) = D.L u ∧ (q g : S) = ψ u := by
  let Φ : G →* D.S × S := ((Units.coeHom _).comp D.ρ).prod ((Units.coeHom _).comp q)
  let π : T l (Option (X × ℕ)) →* D.S × S :=
    (D.L : T l (Option (X × ℕ)) →* D.S).prod (ψ : T l (Option (X × ℕ)) →* S)
  have hΦ : IsLocallyConstant Φ := (D.lc.comp Units.val).prodMk (hl.comp Units.val)
  have r1 := levelRepresentationData_conj_eq_lift_mul l D h D.ρ fun i => unipotent_unit_pow_pow_eq_one l D.filt (D.uni _) (Nat.le_succ n)
  have r2 := levelRepresentationData_conj_eq_lift_mul l D h q hq
  intro g hg
  obtain ⟨u, hu, e⟩ := exists_mem_submonoid_map_eq_of_mem_der Φ hΦ π (Gam l D.w) A ({A, B} ∪ Set.range x) (by
      intro e he
      rcases he with (he | he) | ⟨i, he⟩
      · exact Or.inl he
      · rw [Set.mem_singleton_iff.1 he]
        exact Or.inr ⟨_, oneB_mem_gam l D.w, Prod.ext D.eq.1.symm hψ.1.symm⟩
      · rw [← he]
        exact Or.inr ⟨_, oneX_mem_gam l D.w i, Prod.ext (D.eq.2.1 i).symm (hψ.2.1 i).symm⟩)
    h.2.2.1 (fun u hu => ⟨_, sig_mem_gam l D.w u hu,
      Prod.ext (psiEq_mul_eq_map_sig_mul l _ _ _ D.w r1 D.L D.eq u) (psiEq_mul_eq_map_sig_mul l _ _ _ D.w r2 ψ hψ u)⟩) g hg
  exact ⟨u, hu, congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem levelRepresentationData_sub_mem_iff_eq (D : LevelRepresentationData l A B x c n) (s t : T l (Option (X × ℕ))) :
    s - t ∈ J l wtY n ↔ D.L s = D.L t := by
  rw [← D.ker, map_sub, sub_eq_zero]

theorem fb2_key2 (D : LevelRepresentationData l A B x c n) (h : IsHNNPresentation l A B x c) {S : Type} [Ring S]
    [Algebra (ZMod l) S] (q : G →* Sˣ) (hl : IsLocallyConstant q)
    (hq : ∀ i : X, q (x i) ^ l ^ (n + 1) = 1) (ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] S)
    (hψ : PsiEq l (q A) (q B) (fun i : X => q (x i)) ψ)
    (h0 : ∀ t ∈ J l (wtY (X := X)) n, ψ t = 0) (g : G) (hg : g ∈ Der G)
    (u : T l (Option (X × ℕ))) (hu : (D.ρ g : D.S) = D.L u) : (q g : S) = ψ u := by
  obtain ⟨v, -, e1, e2⟩ := fb2_key l D h q hl hq ψ hψ g hg
  have h1 := h0 _ ((levelRepresentationData_sub_mem_iff_eq l D v u).2 (e1.symm.trans hu))
  rw [map_sub, sub_eq_zero] at h1
  rw [e2, h1]

theorem exists_algHom_psiEq_of_continuous_endomorphism (hPsi : FilteredAlgebraMapExists l) (D : LevelRepresentationData l A B x c n) (h : IsHNNPresentation l A B x c) (φ : G →* G)
    (hφ : Continuous φ) : ∃ ψ : T l (Option (X × ℕ)) →ₐ[ZMod l] D.S,
      PsiEq l (D.ρ (φ A)) (D.ρ (φ B)) (fun i : X => D.ρ (φ (x i))) ψ ∧
      (∀ t ∈ J l (wtY (X := X)) n, ψ t = 0) ∧ ∀ g ∈ Der G, ∀ u : T l (Option (X × ℕ)),
        (D.ρ g : D.S) = D.L u → (D.ρ (φ g) : D.S) = ψ u := by
  obtain ⟨ψ, hψ, hJ⟩ := hPsi X D.S D.I n (D.ρ (φ A)) (D.ρ (φ B)) (fun i : X => D.ρ (φ (x i)))
    D.filt (D.uni _) (D.uni _) fun _ => D.uni _
  have h0 : ∀ t ∈ J l (wtY (X := X)) n, ψ t = 0 :=
    fun t ht => filt_eq_zero_of_mem_of_le l D.filt le_rfl (hJ n t ht)
  exact ⟨ψ, hψ, h0, fun g hg u hu => fb2_key2 l D h (D.ρ.comp φ) (D.lc.comp_continuous hφ)
    (fun i => unipotent_unit_pow_pow_eq_one l D.filt (D.uni _) (Nat.le_succ n)) ψ hψ h0 g hg u hu⟩

end
end AbsoluteGrothendieck.ProLSurfaceCentralSubgroup
