import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Basic
import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.Skeleta.Statements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Topology DoubleCoset

namespace CurveGroupOperations
variable {G H B B' V V' : Type} [Group G] [Group H] {K P : Subgroup G} {J : B → Subgroup G}
  {β : B' → B} {y : B' → G} {D : V → Subgroup G} {ν : V' → V} {a : V' → G} {j : H →* G}

theorem sum_card_fiber [Finite B] [Fintype V] (f : B → V) :
    ∑ v, (Nat.card {b // f b = v} : ℤ) = Nat.card B := by
  rw [← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv f)]

theorem exists_represents [Finite B] (h : K.relIndex P ≠ 0) (J : B → Subgroup G) :
    ∃ (B' : Type) (_ : Fintype B') (β : B' → B) (x : B' → G), Represents K P J β x := by
  have := fun b => (finite_doubleCosets h (J b)).to_subtype
  choose x hx hs using fun i : Σ b, doubleCosets K P (J b) => i.2.2
  refine ⟨_, Fintype.ofFinite _, Sigma.fst, x, hx, fun b g hg => ?_, fun i i' hi k hk z hz e => ?_⟩
  · exact ⟨⟨b, _, g, hg, rfl⟩, rfl,
      mem_doubleCoset.1 ((hs ⟨b, _, g, hg, rfl⟩).subset (mem_doubleCoset_self _ _ _))⟩
  · refine Sigma.subtype_ext hi ?_
    rw [hs, hs, hi]
    exact doubleCoset_eq_of_mem (mem_doubleCoset.2 ⟨k, hk, z, hz, e⟩)

theorem represents_of_existsUnique (hJ : ∀ b, J b ≤ P) (hy : ∀ i, y i ∈ P)
    (h : ∀ b, ∀ g ∈ P, ∃! i, β i = b ∧ g ∈ doubleCoset (y i) (K ⊓ P : Subgroup G) (J b)) :
    Represents K P J β y := by
  refine ⟨hy, fun b g hg => ?_, fun i i' hi k hk z hz e => ?_⟩
  · obtain ⟨i, hi, hg⟩ := (h b g hg).exists
    obtain ⟨k, hk, hz⟩ := mem_doubleCoset.1 hg
    exact ⟨i, hi, k, hk.1, hz⟩
  · have hP := hy i'
    rw [e, P.mul_mem_cancel_right (hJ _ hz), P.mul_mem_cancel_right (hy i)] at hP
    exact (h (β i) _ (hy i')).unique ⟨hi, mem_doubleCoset_self _ _ _⟩
      ⟨rfl, mem_doubleCoset.2 ⟨k, ⟨hk, hP⟩, z, hz, e⟩⟩

theorem Represents.flags {L L' : Type} {I : B × Bool ⊕ L → Subgroup G} {l : L' → L} {x : L' → G}
    (hy : Represents K P J β y) (hI : ∀ h, I (.inl h) = J h.1)
    (hx : Represents K P (fun l => I (.inr l)) l x) :
    Represents K P I (Sum.map (Prod.map β id) l) (Sum.elim (fun h => y h.1) x) := by
  refine ⟨Sum.forall.2 ⟨fun h => hy.mem h.1, hx.mem⟩, ?_, ?_⟩
  · rintro (⟨e, s⟩ | c) g hg
    · obtain ⟨i, rfl, h⟩ := hy.surj e g hg
      exact ⟨.inl (i, s), rfl, by rwa [hI]⟩
    · obtain ⟨i, rfl, h⟩ := hx.surj c g hg
      exact ⟨.inr i, rfl, h⟩
  · rintro (i | i) (i' | i') hi k hk z hz e
    · have hi := Prod.ext_iff.1 (Sum.inl_injective hi)
      exact congrArg _ (Prod.ext (hy.inj i.1 i'.1 hi.1 k hk z ((hI _).le hz) e) hi.2)
    · cases hi
    · cases hi
    · exact congrArg _ (hx.inj i i' (Sum.inr_injective hi) k hk z hz e)

theorem Represents.sum_relIndex [Fintype V'] [DecidableEq V] (ha : Represents j.range P D ν a)
    (hD : ∀ v, D v ≤ P) (hfin : j.range.relIndex P ≠ 0) (v : V) :
    ∑ w : {w // ν w = v}, (twist (a w) j).range.relIndex (D v) = j.range.relIndex P := by
  let X (w : {w // ν w = v}) := D v ⧸ (twist (a w) j).range.subgroupOf (D v)
  let f (c : {w // ν w = v} × D v) : Sigma X := ⟨c.1, QuotientGroup.mk c.2⟩
  let g (c : {w // ν w = v} × D v) : P ⧸ j.range.subgroupOf P :=
    QuotientGroup.mk ⟨c.2 * (a c.1)⁻¹, mul_mem (hD v c.2.2) (inv_mem (ha.mem _))⟩
  have hf : f.Surjective := by
    rintro ⟨w, ⟨d⟩⟩
    exact ⟨(w, d), rfl⟩
  have hg : g.Surjective := by
    rintro ⟨p⟩
    obtain ⟨w, hw, k, hk, z, hz, e⟩ := ha.surj v _ (inv_mem p.2)
    exact ⟨(⟨w, hw⟩, ⟨z, hz⟩⁻¹), Eq.symm <| QuotientGroup.eq.2 <| by
      simpa [Subgroup.mem_subgroupOf, e, mul_assoc] using hk⟩
  have hcard := ncard_range_congr (f := f) (g := g) <| by
    rintro ⟨w, d⟩ ⟨w', d'⟩
    constructor
    · intro h
      obtain rfl : w = w' := congrArg Sigma.fst h
      obtain ⟨k, hk : twist (a w) j k = (d : G)⁻¹ * d'⟩ :=
        QuotientGroup.eq.1 (sigma_mk_injective (β := X) h)
      exact QuotientGroup.eq.2 ⟨k, by simpa [mul_assoc] using congrArg (a w * · * (a w)⁻¹) hk⟩
    · intro h
      obtain ⟨k, hk : j k = (d * (a w)⁻¹)⁻¹ * (d' * (a w')⁻¹)⟩ := QuotientGroup.eq.1 h
      obtain rfl : w = w' := Subtype.ext <| ha.inj w' w (w.2.trans w'.2.symm) _ ⟨k, rfl⟩
        ((d' : G)⁻¹ * d) (by rw [w'.2]; exact (d'⁻¹ * d).2) (by rw [hk]; group)
      exact congrArg (Sigma.mk (β := X) w) (QuotientGroup.eq.2 ⟨k, by simp [hk, mul_assoc]⟩)
  rw [hf.range_eq, hg.range_eq, Set.ncard_univ, Set.ncard_univ] at hcard
  have := Nat.finite_of_card_ne_zero (hcard.trans_ne hfin)
  have (w : {w // ν w = v}) : Finite (X w) := Finite.of_injective _ (sigma_mk_injective (β := X))
  exact (Nat.card_sigma (β := X)).symm.trans hcard

theorem Represents.fiber (hy : Represents j.range P J β y) (ha : Represents j.range P D ν a)
    (hD : ∀ v, D v ≤ P) {vertex : B → V} {t : B → P} (hJ : ∀ b, conjugate (t b : G) (J b) ≤ D (vertex b))
    {vertex' : B' → V'} {u : B' → H} {d : B' → G} (hν : ∀ i, ν (vertex' i) = vertex (β i))
    (hd : ∀ i, d i ∈ D (ν (vertex' i))) (he : ∀ i, y i = j (u i) * a (vertex' i) * d i * t (β i))
    (w : V') :
    Represents (twist (a w) j).range (D (ν w))
      (fun b : {b // vertex b = ν w} => conjugate (t b : G) (J b))
      (fun i : {i // vertex' i = w} => ⟨β i, by rw [← hν, i.2]⟩) (fun i => d i) := by
  refine ⟨fun ⟨i, hi⟩ => hi ▸ hd i, ?_, ?_⟩
  · rintro ⟨b, hb⟩ g hg
    obtain ⟨i, rfl, _, ⟨k, rfl⟩, z, hz, e⟩ :=
      hy.surj b (a w * g * t b) (mul_mem (mul_mem (ha.mem w) (hD _ hg)) (t b).2)
    replace e := eq_inv_mul_of_mul_eq (eq_mul_inv_of_mul_eq e)
    have hz' : t (β i) * z * (t (β i) : G)⁻¹ ∈ conjugate (t (β i) : G) (J (β i)) := by
      simpa [mul_assoc] using hz
    have hw := (hν i).trans hb
    obtain rfl := ha.inj (vertex' i) w hw.symm _ ⟨k * u i, rfl⟩ _
      (mul_mem (mul_mem (hd i) (hν i ▸ hJ _ hz')) (inv_mem (hw ▸ hg))) (by rw [e, he, map_mul]; group)
    exact ⟨⟨i, rfl⟩, rfl, _, ⟨k * u i, rfl⟩, _, hz', by simp [e, he, mul_assoc]⟩
  · rintro ⟨i, hi⟩ ⟨i', hi'⟩ hβ _ ⟨k, rfl⟩ z hz (e : d i' = _)
    replace hβ : β i' = β i := congrArg Subtype.val hβ
    exact Subtype.ext <| hy.inj i i' hβ _ ⟨u i' * k * (u i)⁻¹, rfl⟩ _ (mem_conjugate.1 hz)
      (by simp [he, e, hi, hi', hβ, mul_assoc])

variable [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace H]

theorem Represents.exists_extension (ha : Represents j.range P D ν a) (hD : ∀ v, D v ≤ P)
    (hj : IsOpenMap j) (ψ : V' → P.comap j → Prop) (hloc : ∀ w, IsLocallyConstant (ψ w))
    (hinv : ∀ w (x d : P.comap j), twist (a w) j d ∈ D (ν w) → (ψ w (x * d) ↔ ψ w x)) :
    ∃ φ : V → P → Prop, (∀ v, IsLocallyConstant (φ v)) ∧
      ∀ w (u : P.comap j) (x : P), ∀ d ∈ D (ν w), x = j u * a w * d → (φ (ν w) x ↔ ψ w u) := by
  let φ (v : V) (x : P) : Prop :=
    ∃ w, ν w = v ∧ ∃ u : P.comap j, ∃ d ∈ D v, x = j u * a w * d ∧ ψ w u
  have key (w) (u : P.comap j) (x : P) (d) (hd : d ∈ D (ν w)) (e : x = j u * a w * d) :
      φ (ν w) x ↔ ψ w u := by
    refine ⟨fun ⟨w', hw, u', d', hd', e', h⟩ => ?_, fun h => ⟨w, rfl, u, d, hd, e, h⟩⟩
    replace e' := eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq (e'.symm.trans e))
    have hmem := mul_mem hd (inv_mem hd')
    obtain rfl := ha.inj w w' hw _ ⟨(u' : H)⁻¹ * u, rfl⟩ _ hmem (by simp [e', mul_assoc])
    exact (hinv _ u (u⁻¹ * u') (by simpa [e', mul_assoc] using hmem)).1 (by simpa using h)
  refine ⟨φ, fun v => (IsLocallyConstant.iff_exists_open _).2 fun x => ?_, key⟩
  obtain ⟨w, rfl, u, hu, d, hd, e⟩ := ha.surj_comap hD v x.2
  let F (u : P.comap j) : P := ⟨j u, u.2⟩ * ⟨a w, ha.mem w⟩ * ⟨d, hD _ hd⟩
  have hF : IsOpenMap F := (isOpenMap_mul_right (G := P) _).comp <|
    (isOpenMap_mul_right (G := P) _).comp (hj.restrictPreimage P)
  refine ⟨_, hF _ ((hloc w).isOpen_fiber (ψ w ⟨u, hu⟩)), ⟨⟨u, hu⟩, rfl, Subtype.ext e.symm⟩, ?_⟩
  rintro _ ⟨u', hu', rfl⟩
  rwa [key w u' (F u') d hd rfl, key w ⟨u, hu⟩ x d hd e]

variable {q : ℕ} [Fact q.Prime] {L : Type} {π : G →* LocalGalois q} {C : L → Subgroup G} {m : ℤ}

theorem conjugate_flag_le (S : Skeleton π P C m) (b : S.E × Bool ⊕ L) :
    conjugate (S.t b : G) (Sum.elim (fun h => S.M h.1) C b ⊓ π.ker) ≤ S.vertexGroup (S.vertex b) :=
  (conjugate_inf_ker _ _ π).ge.trans ((S.component _).curve.le ⟨b, rfl⟩)

theorem flag_le (S : Skeleton π P C m) (b : S.E × Bool ⊕ L) :
    Sum.elim (fun h => S.M h.1) C b ⊓ π.ker ≤ P := by
  simpa only [conjugate_conjugate, inv_mul_cancel, conjugate_one] using
    conjugate_le (inv_mem (S.t b).2) ((conjugate_flag_le S b).trans (S.vertex_le _))

end CurveGroupOperations

open CurveGroupOperations

theorem skeletonImage : SkeletonImage := by
  intro q _ G H L _ _ _ _ _ _ _ _ _ _ _ _ _ f π P C m hf _ S
  refine ⟨{
    V := S.V
    E := S.E
    vertex := S.vertex
    N v := (S.N v).map f
    M e := (S.M e).map f
    t b := f.subgroupMap P (S.t b)
    weight := S.weight
    sum_weight := S.sum_weight
    isClosed := hf.isClosedMap _ S.isClosed
    le_ker := Subgroup.map_le_iff_le_comap.2 S.le_ker
    vertex_le v := (map_inf_ker f π _).trans_le (Subgroup.map_mono (S.vertex_le v))
    component v := ((S.component v).map hf).reindex (.refl _) ?_
    connected φ hloc hinv hedge v w x y := ?_ }⟩
  · rintro ⟨_ | _, _⟩ <;> exact (map_conjugate f _ _).symm
  · obtain ⟨x, rfl⟩ := f.subgroupMap_surjective P x
    obtain ⟨y, rfl⟩ := f.subgroupMap_surjective P y
    refine S.connected (fun v x => φ v (f.subgroupMap P x))
      (fun v => (hloc v).comp_continuous ((hf.comp continuous_subtype_val).subtype_mk _))
      (fun v x d hd => ?_) (fun e x => ?_) v w x y
    · rw [map_mul]
      exact hinv v _ _ ⟨d, hd, rfl⟩
    · simpa only [map_mul, map_inv] using hedge e (f.subgroupMap P x)

theorem skeletonCusps : SkeletonCusps := by
  intro q _ G L L' _ _ _ _ _ _ _ π P C C' m l hπ hbot hclosed hnear S
  choose x hx hnear using hnear
  have := Finite.of_injective l l.injective
  let β : S.E × Bool ⊕ L' ↪ S.E × Bool ⊕ L := .sumMap (.refl _) l
  refine ⟨{
    V := S.V
    E := S.E
    vertex b := S.vertex (β b)
    N := S.N
    M := S.M
    t := Sum.elim (fun h => S.t (.inl h)) fun i => S.t (.inr (l i)) * ⟨x i, hx i⟩⁻¹
    weight v := S.weight v - Nat.card {b // S.vertex b = v} + Nat.card {b // S.vertex (β b) = v}
    sum_weight := ?_
    isClosed := S.isClosed
    le_ker := S.le_ker
    vertex_le := S.vertex_le
    component v := ((S.component v).drop hπ (β.subtypeMap fun _ h => h) ?_).congr_near ?_ ?_
    connected := S.connected }⟩
  · simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_card_fiber, S.sum_weight,
      Nat.card_sum, Nat.cast_add]
    ring
  · rintro ⟨h | c, hv⟩ hb
    · exact (hb ⟨⟨.inl h, hv⟩, rfl⟩).elim
    · rw [conjugate_inf_ker, Sum.elim_inr, hbot c, conjugate_bot]
      rintro ⟨i, rfl⟩
      exact hb ⟨⟨.inr i, hv⟩, rfl⟩
  · rintro ⟨h | i, hv⟩
    exacts [(S.component v).isClosed_flag ⟨.inl h, hv⟩, isClosed_conjugate _ (hclosed i)]
  · rintro ⟨h | i, hv⟩
    · exact .of_forall fun _ _ _ => Iff.rfl
    filter_upwards [hnear i] with σ hσ e he
    change e ∈ conjugate (S.t (.inr (l i)) * (x i)⁻¹) (C' i) ↔
      e ∈ conjugate (S.t (.inr (l i)) : G) (C (l i))
    rw [mem_conjugate, hσ]
    · simp [mul_assoc]
    · simp [π.mem_ker.1 (S.le_ker (hx i)), π.mem_ker.1 (S.le_ker (S.t (.inr (l i))).2), he]

theorem skeletonCover : SkeletonCover := by
  intro q _ G H L L' _ _ _ _ _ _ _ _ _ _ _ _ _ j π P C m l x hj hπ hx S
  classical
  have hfin : j.range.relIndex P ≠ 0 :=
    relIndex_ne_zero S.isClosed.isCompact (hj.isOpen_range.preimage continuous_subtype_val)
  obtain ⟨V, _, ν, a, ha⟩ := exists_represents hfin S.vertexGroup
  obtain ⟨E, _, ε, c, hc⟩ := exists_represents hfin S.edgeGroup
  let β : E × Bool ⊕ L' → S.E × Bool ⊕ L := Sum.map (Prod.map ε id) l
  let y : E × Bool ⊕ L' → G := Sum.elim (fun h => c h.1) fun i => x i
  have hy : Represents j.range P (fun b => Sum.elim (fun h => S.M h.1) C b ⊓ π.ker) β y :=
    hc.flags (fun _ => rfl) (represents_of_existsUnique (fun l => flag_le S (.inr l)) (fun i => (x i).2) hx)
  choose vertex hν u hu d hd he using fun i => ha.surj_comap S.vertex_le (S.vertex (β i))
    (mul_mem (hy.mem i) (inv_mem (S.t (β i)).2))
  replace hd (i) : d i ∈ S.vertexGroup (ν (vertex i)) := hν i ▸ hd i
  replace he (i) := eq_mul_of_mul_inv_eq (he i)
  have hcomp (w : V) : π.comp (twist (a w) j) = π.comp j :=
    MonoidHom.ext fun h => by simp [π.mem_ker.1 (S.le_ker (ha.mem w))]
  have : Nonempty V := (ha.surj (Classical.arbitrary _) 1 P.one_mem).nonempty
  refine ⟨{
    V := V
    E := E
    vertex := vertex
    N w := (S.N (ν w)).comap (twist (a w) j)
    M e := (conjugate (c e) (S.M (ε e))).comap j
    t i := ⟨u i, hu i⟩⁻¹
    weight w := (twist (a w) j).range.relIndex (S.vertexGroup (ν w)) * S.weight (ν w)
    sum_weight := ?_
    isClosed := S.isClosed.preimage hj.continuous
    le_ker _ h := S.le_ker h
    vertex_le w := Subgroup.comap_mono (f := j) <|
      (conjugate_inf_ker _ _ π).trans_le (conjugate_le (ha.mem w) (S.vertex_le (ν w)))
    component w := ?_
    connected ψ hloc hinv hedge w w' k k' := ?_ }⟩
  · refine Eq.trans ?_ (congrArg _ S.sum_weight)
    rw [← Fintype.sum_fiberwise ν, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← ha.sum_relIndex S.vertex_le hfin v, Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w _ => by rw [w.2]
  · have hw := hy.fiber ha S.vertex_le (conjugate_flag_le S) hν hd he w
    simp only [← conjugate_inf_ker] at hw
    rw [← hcomp w]
    refine ((S.component (ν w)).comap hπ (isOpenEmbedding_twist (a w) hj) hw).reindex (.refl _) ?_
    rintro ⟨i, rfl⟩
    trans conjugate (u i)⁻¹ ((conjugate (y i) (Sum.elim (fun h => S.M h.1) C (β i))).comap j)
    · cases i <;> rfl
    · ext; simp [he, mul_assoc]
  · obtain ⟨φ, hφ, key⟩ := ha.exists_extension S.vertex_le hj.isOpenMap ψ hloc
      fun w x d h => hinv w x d h.1
    have hvertex (w : V) (k : P.comap j) :=
      key w k (⟨j k, k.2⟩ * ⟨a w, ha.mem w⟩) 1 (one_mem _) (mul_one _).symm
    rw [← hvertex, ← hvertex]
    refine S.connected φ hφ (fun v g z hz => ?_) (fun e g => ?_) _ _ _ _
    · obtain ⟨w, rfl, k, hk, d, hd, e⟩ := ha.surj_comap S.vertex_le v g.2
      rw [key w ⟨k, hk⟩ g d hd e]
      exact key w _ _ (d * z) (mul_mem hd ⟨hz, S.le_ker z.2⟩) (by simp [e, mul_assoc])
    · obtain ⟨e, rfl, k, hk, z, hz, hg⟩ := hc.surj_comap (fun e => flag_le S (.inl (e, true))) e g.2
      have hflag (i) (hz : z ∈ Sum.elim (fun h => S.M h.1) C (β i) ⊓ π.ker) (hg : g = j k * y i * z) :
          φ (S.vertex (β i)) (g * (S.t (β i))⁻¹) ↔ ψ (vertex i) (⟨k, hk⟩ * ⟨u i, hu i⟩⁻¹⁻¹) := by
        rw [← hν]
        refine key _ _ _ (d i * (S.t (β i) * z * (S.t (β i) : G)⁻¹)) (mul_mem (hd i) ?_)
          (by simp [hg, he, mul_assoc])
        rw [hν]
        exact conjugate_flag_le S _ (by simpa [mul_assoc] using hz)
      exact (hflag (.inl (e, false)) hz hg).trans <|
        (hedge e _).trans (hflag (.inl (e, true)) hz hg).symm

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
