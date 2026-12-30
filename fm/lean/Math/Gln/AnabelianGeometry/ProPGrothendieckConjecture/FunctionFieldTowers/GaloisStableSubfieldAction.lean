import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.GaloisPlacesAbove

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))

section
variable {k Q KK : Type} [Field k] [Field KK] [Algebra k KK] [Group Q] (af : Q →* RingAut KK)

theorem gal_mul (d e : Q) (z : KK) : af (d * e) z = af d (af e z) := by rw [map_mul]; rfl
theorem gal_inv (d : Q) (z : KK) : af d⁻¹ (af d z) = z := by rw [← gal_mul, inv_mul_cancel, map_one]; rfl
theorem gal_inv' (d : Q) (z : KK) : af d (af d⁻¹ z) = z := by rw [← gal_mul, mul_inv_cancel, map_one]; rfl

def gal_res (K1 : IntermediateField k KK) (h : ∀ d, ∀ z ∈ K1, af d z ∈ K1) : Q →* RingAut K1 :=
  MonoidHom.mk' (fun d =>
    { toFun := fun z => ⟨af d z, h d z z.2⟩
      invFun := fun z => ⟨af d⁻¹ z, h _ z z.2⟩
      left_inv := fun z => Subtype.ext (gal_inv af d z)
      right_inv := fun z => Subtype.ext (gal_inv' af d z)
      map_mul' := fun x y => Subtype.ext (map_mul (af d) (x : KK) y)
      map_add' := fun x y => Subtype.ext (map_add (af d) (x : KK) y) })
    fun d e => RingEquiv.ext fun z => Subtype.ext (gal_mul af d e z)

theorem gal_res_coe (K1 : IntermediateField k KK) (h) (d : Q) (z : K1) : (gal_res af K1 h d z : KK) = af d z := rfl

theorem gal_mem (hc : ∀ d c, af d (algebraMap k KK c) = algebraMap k KK c) (V : Subgroup Q) (z : KK) :
    z ∈ fx k af V ↔ ∀ d ∈ V, af d z = z := by
  refine ⟨fun hz d hd => ?_, fun hz => subset_adjoin k _ hz⟩
  have : fx k af V ≤ (RingHom.eqLocusField (af d : KK →+* KK) (RingHom.id KK)).toIntermediateField (hc d) :=
    adjoin_le_iff.2 fun w hw => hw d hd
  exact this hz

theorem gal_ram [CharZero k] (hc : ∀ d c, af d (algebraMap k KK c) = algebraMap k KK c)
    (K1 : IntermediateField k KK) (h : ∀ d, ∀ z ∈ K1, af d z ∈ K1) [FiniteDimensional K1 KK]
    (htf : ∀ d : Q, IsOfFinOrder d → d = 1)
    (hr : ∃ S : Finset (Place k KK), ∀ (O : Place k KK) (d : Q), d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O → ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O0 O) :
    ∃ S : Finset (Place k K1), ∀ (O : Place k K1) (d : Q), d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo (gal_res af K1 h) d O O →
      ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo (gal_res af K1 h) f O0 O := by
  classical
  have : CharZero K1 := algebraRat.charZero _
  obtain ⟨a1, a2, a3⟩ := galois_exists_place_below_and_finite_places_above (k := k) (K := K1) (L := KK)
  obtain ⟨S, hS⟩ := hr
  choose R hR using a2
  refine ⟨S.image R, fun O1 d hd hm => ?_⟩
  obtain ⟨O, hO⟩ := a1 O1
  have hO' : ∀ z : K1, z ∈ O1.1 ↔ (z : KK) ∈ O.1 := fun z => by rw [← hO]; rfl
  have hn : ∀ (n : ℕ) (z : K1), z ∈ O1.1 ↔ gal_res af K1 h (d ^ n) z ∈ O1.1 := fun n => by
    induction n with
    | zero => intro z; rw [pow_zero, map_one]; rfl
    | succ n ih => intro z; rw [pow_succ', gal_mul, ← hm, ih]
  let P : ℕ → Place k KK := fun n => ⟨O.1.comap (af (d ^ n) : KK →+* KK), fun c => by
      change af (d ^ n) _ ∈ O.1
      rw [hc]; exact O.2.1 c, fun e => O.2.2 (top_le_iff.1 fun z _ => by
      have : af (d ^ n)⁻¹ z ∈ O.1.comap (af (d ^ n) : KK →+* KK) := by rw [e]; trivial
      change af (d ^ n) _ ∈ O.1 at this
      rwa [gal_inv'] at this)⟩
  have hP : ∀ n, P n ∈ {O : Place k KK | O.1.comap (algebraMap K1 KK) = O1.1} := fun n =>
    SetLike.ext fun z => by rw [hn n, hO']; rfl
  obtain ⟨n, m, hnm, e⟩ := (a3 O1).exists_lt_map_eq_of_forall_mem hP
  have he : d ^ m * (d ^ n)⁻¹ ≠ 1 := fun e => hd (htf d (by
    by_contra hf
    exact hnm.ne' (injective_pow_iff_not_isOfFinOrder.2 hf (mul_inv_eq_one.1 e))))
  obtain ⟨O0, h0, f, hf⟩ := hS O _ he fun z => by
    have : af (d ^ n)⁻¹ z ∈ (P n).1 ↔ af (d ^ n)⁻¹ z ∈ (P m).1 := by rw [e]
    change af (d ^ n) _ ∈ O.1 ↔ af (d ^ m) _ ∈ O.1 at this
    rwa [gal_inv', ← gal_mul] at this
  refine ⟨R O0, Finset.mem_image_of_mem R h0, f, fun z => ?_⟩
  rw [hO', ← hR O0]
  exact hf z
end

variable {k Q} in
omit [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem gal_lvl (hGA : TowerGaloisCorrespondence k Q) (T : BranchedGaloisCover k Q) (V : Subgroup Q) (hV : IsOpen (V : Set Q)) (E : IntermediateField k T.KK)
    (h1 : fx k T.af ⊤ ≤ E) (h2 : E ≤ fx k T.af V) (h3 : ∀ d, (∀ z ∈ E, T.af d z = z) → d ∈ V) : E = fx k T.af V := by
  have hd := ((hGA T).2.1 V hV).2.1
  rw [relfinrank_eq_finrank_of_le (h1.trans h2)] at hd
  have : Finite (Q ⧸ V) := V.quotient_finite_of_isOpen hV
  have hi : V.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have : FiniteDimensional (fx k T.af ⊤) (extendScalars (h1.trans h2)) :=
    Module.finite_of_finrank_pos (by rw [hd]; exact Nat.pos_of_ne_zero hi)
  have hle : extendScalars h1 ≤ extendScalars (h1.trans h2) := h2
  have : FiniteDimensional (fx k T.af ⊤) (extendScalars h1) :=
    FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion_injective hle)
  let F : Q ⧸ V → (extendScalars h1 →ₐ[fx k T.af ⊤] T.KK) := fun q =>
    { toRingHom := (T.af q.out : T.KK →+* T.KK).comp (algebraMap _ T.KK)
      commutes' := fun c => (gal_mem T.af T.lin.1 ⊤ c).1 c.2 _ trivial }
  have hF : Function.Injective F := fun q r e => by
    rw [← q.out_eq, ← r.out_eq]
    refine QuotientGroup.eq.2 (h3 _ fun z hz => ?_)
    have : T.af q.out z = T.af r.out z := DFunLike.congr_fun e ⟨z, hz⟩
    rw [gal_mul, ← this, gal_inv]
  have : Module.Free (fx k T.af ⊤) (extendScalars h1) := Module.Free.of_divisionRing _ _
  have h4 := (Nat.card_le_card_of_injective F hF).trans (card_algHom_le_finrank _ _ _)
  have h5 := eq_of_le_of_finrank_le hle (hd.le.trans h4)
  exact SetLike.ext fun z => SetLike.ext_iff.1 h5 z

theorem gal_of (hGN : GenusBasicProperties k) (hGA : TowerGaloisCorrespondence k Q) (hTF : SurfaceGroupTorsionFree₂ p Q a b) : GaloisSubtowerOfLevelFamily p k Q a b := by
  intro hS T Y ⟨hY, hF⟩
  let V0 : OpenNormalSubgroup Q := { toOpenSubgroup := ⊤, isNormal' := Subgroup.normal_top }
  have : Nonempty (OpenNormalSubgroup Q) := ⟨V0⟩
  have hdir : Directed (· ≤ ·) Y := fun V W => ⟨V ⊓ W, hY inf_le_left, hY inf_le_right⟩
  set K1 := ⨆ V, Y V with hK
  have hm : ∀ z, z ∈ K1 ↔ ∃ V, z ∈ Y V := fun z => by
    rw [← SetLike.mem_coe, hK, coe_iSup_of_directed hdir]; simp
  have hYK : ∀ V, Y V ≤ K1 := fun V => le_iSup Y V
  have hst : ∀ d, ∀ z ∈ K1, T.af d z ∈ K1 := fun d z hz => by
    obtain ⟨V, hV⟩ := (hm z).1 hz
    exact hYK V ((hF V).1 d z hV)
  have hYf : ∀ V, Y V ≤ fx k T.af V.toSubgroup := fun V z hz =>
    (gal_mem T.af T.lin.1 _ z).2 fun d hd => ((hF V).2.1 d).2 hd z hz
  have hc1 : ∀ d c, gal_res T.af K1 hst d (algebraMap k K1 c) = algebraMap k K1 c :=
    fun d c => Subtype.ext (T.lin.1 d c)
  have hm1 : ∀ V (z : K1), z ∈ fx k (gal_res T.af K1 hst) V ↔ (z : T.KK) ∈ fx k T.af V := fun V z => by
    rw [gal_mem _ hc1, gal_mem _ T.lin.1]
    simp only [Subtype.ext_iff, gal_res_coe]
  obtain ⟨n0, hn0⟩ := T.curveCondition
  obtain ⟨y, hy0, hy⟩ := gal_tr (hF V0).2.2.choose_spec.2
  have hyM : y ∈ fx k T.af ⊤ := hYf V0 hy0
  have htop : K1 ⊔ fx k T.af ⊤ = ⊤ := top_le_iff.1 fun z _ => by
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (T.lin.2 z)
      (show T.af 1 z = z by rw [map_one]; rfl)
    have e := gal_lvl hGA T V.toSubgroup V.isOpen (Y V ⊔ fx k T.af ⊤) le_sup_right
      (sup_le (hYf V) (adjoin.mono _ _ _ fun w hw d _ => hw d trivial))
      fun d hd => ((hF V).2.1 d).1 fun w hw => hd w ((le_sup_left : Y V ≤ _) hw)
    have hz : z ∈ fx k T.af V.toSubgroup := (gal_mem _ T.lin.1 _ _).2 fun d hd => hV hd
    rw [← e] at hz
    exact sup_le_sup_right (hYK V) _ hz
  have := gal_fin hn0 hy hyM (hYK V0 hy0) htop
  have hcrv : ∃ n, IsFunctionFieldOfGenus k (fx k (gal_res T.af K1 hst) ⊤) n := by
    let j : fx k (gal_res T.af K1 hst) ⊤ →ₐ[k] fx k T.af ⊤ :=
      (K1.val.comp (fx k (gal_res T.af K1 hst) ⊤).val).codRestrict (fx k T.af ⊤).toSubalgebra
        fun z => (hm1 ⊤ z).1 z.2
    obtain ⟨m, -, hm', -⟩ := (hGN _ _ _ hn0).2 j fun e => by
      have : j ⟨⟨y, hYK V0 hy0⟩, (hm1 ⊤ _).2 hyM⟩ ∈ j.fieldRange := ⟨_, rfl⟩
      rw [e, mem_bot] at this
      obtain ⟨c, hc⟩ := this
      have hc' : algebraMap k T.KK c = y := congrArg Subtype.val hc
      exact hy (hc' ▸ isAlgebraic_algebraMap c)
    exact ⟨m, hm'⟩
  let T1 : BranchedGaloisCover k Q :=
    { KK := K1
      af := gal_res T.af K1 hst
      lin := ⟨hc1, fun z => by simpa only [Subtype.ext_iff, gal_res_coe] using T.lin.2 z⟩
      inj := (injective_iff_map_eq_one _).2 fun d hd => by
        by_contra hne
        obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
          (isOpen_compl_singleton (x := d)) (fun e => hne (Set.mem_singleton_iff.1 e).symm)
        refine hV (((hF V).2.1 d).1 fun z hz => ?_) rfl
        have := gal_res_coe T.af K1 hst d ⟨z, hYK V hz⟩
        rw [hd] at this
        exact this.symm
      curveCondition := hcrv
      ram := gal_ram T.af T.lin.1 K1 hst (hTF hS) T.ram }
  refine ⟨T1, K1.val, fun d z => rfl, fieldRange_val K1, ?_⟩
  obtain ⟨m, hm'⟩ := hcrv
  obtain ⟨s, hs⟩ := gal_fg hm'
  choose W hW using fun z : K1 => (hm z).1 z.2
  obtain ⟨N, hN⟩ : ∃ N : OpenNormalSubgroup Q, ∀ z ∈ s, (z : T.KK) ∈ Y N := by
    classical
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨V0, by simp⟩
    | insert x s _ ih =>
      obtain ⟨N, hN⟩ := ih
      refine ⟨N ⊓ W x, fun z hz => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hY inf_le_right (hW _)
      · exact hY inf_le_left (hN z hz)
  refine ⟨N.toSubgroup, N.isOpen, fun V hVo hVn hVN => ?_⟩
  let V' : OpenNormalSubgroup Q := { toOpenSubgroup := ⟨V, hVo⟩, isNormal' := hVn }
  have hV' : V' ≤ N := hVN
  have e : (Y V').comap K1.val = fx k (gal_res T.af K1 hst) V :=
    gal_lvl hGA T1 V hVo ((Y V').comap K1.val)
      (hs.ge.trans (adjoin_le_iff.2 fun z hz => hY hV' (hN z hz)))
      (fun z hz => (hm1 V z).2 (hYf V' hz))
      fun d hd => ((hF V').2.1 d).1 fun z hz => congrArg Subtype.val (hd ⟨z, hYK V' hz⟩ hz)
  obtain ⟨n, hn, hG⟩ := (hF V').2.2
  refine ⟨n, hn, ?_⟩
  change IsFunctionFieldOfGenus k (fx k (gal_res T.af K1 hst) V) n
  rw [← e]
  let φ : Y V' ≃+* (Y V').comap K1.val :=
    { toFun := fun z => ⟨⟨z, hYK V' z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact ((hGN _ _ _ hG).1 (RingEquiv.refl k) φ (fun _ => rfl) n).2 rfl
end ProPGrothendieck
