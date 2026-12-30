import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.AnticyclotomicLayers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.SmoothCochains
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
noncomputable section
namespace ArtinSoluble.R.LayerTower
open Setting DiscreteCohomology Dual
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {U : LimitField p} {S S' : Set (Place p)}
  {c : D.GK → D.GK → ZMod p}

def inertiaOff (D : Setting p) (S : Set (Place p)) : Set D.GK := {t | ∃ w ∉ S, (t : 𝔾 p) ∈ w.I}

def Triv (H : Subgroup (𝔾 p)) (c : D.GK → D.GK → ZMod p) (b : D.GK → ZMod p) : Prop :=
  Continuous b ∧ ∀ x ∈ H.subgroupOf D.K, ∀ y ∈ H.subgroupOf D.K, b y - b (x * y) + b x = c x y

def Coc (H : Subgroup (𝔾 p)) (c : D.GK → D.GK → ZMod p) : Prop :=
  Continuous (Function.uncurry c) ∧ ∀ x ∈ H.subgroupOf D.K, ∀ y ∈ H.subgroupOf D.K, ∀ z ∈ H.subgroupOf D.K,
    c y z - c (x * y) z + c x (y * z) - c x y = 0

theorem exists_extension {f : U.toSubgroup → ZMod p} (hf : Continuous f) :
    ∃ F : D.GK → ZMod p, Continuous F ∧ ∀ (x : D.GK) (hx : (x : 𝔾 p) ∈ U), F x = f ⟨x, hx⟩ := by
  classical
  let F : 𝔾 p → ZMod p := fun x => if hx : x ∈ U then f ⟨x, hx⟩ else 0
  have h1 : ContinuousOn F U := continuousOn_iff_continuous_restrict.2 (hf.congr fun x => (dif_pos x.2 : F x = _).symm)
  have h2 : ContinuousOn F (U : Set (𝔾 p))ᶜ := continuousOn_const.congr fun x hx => dif_neg hx
  have : Continuous F := by simpa using h1.union_of_isOpen h2 U.isOpen U.isClosed.isOpen_compl
  exact ⟨fun x => F x, this.comp continuous_subtype_val, fun x hx => dif_pos hx⟩

theorem isTwist_trivial (hU : U ≤ D.K) : IsTwist (Representation.trivial ℤ U.toSubgroup (ZMod p)) :=
  ⟨⟨1, by simp⟩, fun g a => by
    rw [pmul_eq_of_cast (n := 1) (k := 1) (by simp) (by rw [eps_mod (hU g.2), Nat.cast_one])]; simp⟩

theorem Coc.mem (hc : Coc U c) (hU : U.toSubgroup ≤ D.K) (H : Subgroup (𝔾 p)) :
    (fun a b => c (Subgroup.inclusion hU a) (Subgroup.inclusion hU b)) ∈
      Z2 (Representation.trivial ℤ U.toSubgroup (ZMod p)) H := by
  have hi : Continuous (Subgroup.inclusion hU) := continuous_subtype_val.subtype_mk _
  refine ⟨smoothOn₂_of_continuous (hc.1.comp (hi.prodMap hi)), fun x y z _ _ _ => ?_⟩
  simp only [map_mul, Representation.trivial_apply]
  linear_combination -hc.2 (Subgroup.inclusion hU x) x.2 (Subgroup.inclusion hU y) y.2 (Subgroup.inclusion hU z) z.2

theorem Coc.triv_of_degree (hc : Coc U c) (hU : U ≤ D.K) {L : LimitField p} (hL : L ≤ U) {v : Place p}
    (hv : p ∣ L.toSubgroup.relIndex (v.D ⊓ U)) : ∃ b, Triv (v.D ⊓ L) c b := by
  obtain ⟨u, hu, h⟩ := mem_B2_of_degree (w := v) (isTwist_trivial hU) L
    (fun x => by simp [(ZMod.natCast_eq_zero_iff _ _).2 hv]) (hc.mem hU _)
  obtain ⟨u', hu', e⟩ := exists_continuous hu
  obtain ⟨b, hb, e'⟩ := exists_extension (D := D) hu'
  have k : ∀ x (hx : x ∈ (v.D ⊓ L).subgroupOf D.K), b x = u ⟨x, hL hx.2⟩ := fun x hx =>
    (e' x (hL hx.2)).trans (e _ hx)
  refine ⟨b, hb, fun x hx y hy => ?_⟩
  rw [k x hx, k y hy, k _ (mul_mem hx hy)]
  exact (h ⟨x, hL hx.2⟩ ⟨y, hL hy.2⟩ hx hy).symm

theorem exists_good (hS : IsPrimeSet D.K S) {O : Set (𝔾 p)} (hO : IsOpen O) {g : 𝔾 p} (hg : g ∈ O) (hK : g ∈ D.K) :
    ∃ w, D.Good w ∧ w.IsMoving ∧ (∀ h : 𝔾 p, h • w ∉ S) ∧ ∃ x ∈ w.D, x ∈ O := by
  have key : ∀ {O : Set (𝔾 p)} {g}, IsOpen O → g ∈ O → ∃ V : LimitField p, ∀ x ∈ V, g * x ∈ O := fun {O g} hO hg =>
    let ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (hO.preimage (f := (g * ·)) (by fun_prop)) (by simpa using hg)
    ⟨V.toOpenSubgroup, fun _ hx => hV hx⟩
  obtain ⟨V, hV⟩ := key hO hg
  obtain ⟨x, hx, -, -, hgood⟩ := D.exists_goodElt hK V
  obtain ⟨W, hW⟩ := key (hO.inter D.isOpen_goodElt) ⟨hV x hx, hgood⟩
  obtain ⟨q, hq, -, -, hqS, -, -, -, h⟩ := chebotarev hS hgood.1 (Set.countable_singleton W)
  have := hW _ (h W rfl).2
  rw [mul_inv_cancel_left] at this
  exact ⟨q.w, ⟨hq.moving.not_mem_pPlaces, _, hq.isFrob.mem_D, this.2⟩, hq.moving, hqS, _, hq.isFrob.mem_D, this.1⟩

theorem Coc.triv_of_local (hc : Coc U c) (hU : U ≤ D.K) (hS : IsLevel U S) (hS' : IsPrimeSet D.K S')
    (hJ : Inv2 (inertiaOff D S) (U.toSubgroup.subgroupOf D.K) c) (hloc : ∀ v ∈ S, ∃ b, Triv (v.D ⊓ U) c b) :
    ∃ Q, IsPrimeSet U Q ∧ (∀ w ∈ Q, D.Good w ∧ w.IsMoving ∧ w ∉ S') ∧ ∃ b, Triv U c b ∧
      ∀ t ∈ inertiaOff D (S ∪ Q), (t : 𝔾 p) ∈ U → b t = b 1 := by
  let α := Representation.trivial ℤ U.toSubgroup (ZMod p)
  let i : U.toSubgroup →* D.GK := Subgroup.inclusion hU
  have hα : IsTwist α := isTwist_trivial hU
  have hfin : IsFin p α := ⟨inferInstance, fun _ => ⟨default, fun _ _ => rfl⟩, hα.tors⟩
  have := finite_Z1S hfin hS.1
  have : ∀ h : {h : Z1S α S // h.1 ≠ 0}, ∃ w, D.Good w ∧ w.IsMoving ∧ (∀ g : 𝔾 p, g • w ∉ S') ∧
      ∃ x : U.toSubgroup, (x : 𝔾 p) ∈ w.D ∧ h.1.1 x ≠ 0 := by
    rintro ⟨⟨h, ⟨⟨V, hV⟩, -⟩, -⟩, h0⟩
    obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
    obtain ⟨w, h1, h2, h3, x, hx, hO⟩ := exists_good hS' (g := g)
      ((U.isOpen.inter V.isOpen).preimage (f := ((g : 𝔾 p)⁻¹ * ·)) (by fun_prop)) (by simp) (hU g.2)
    exact ⟨w, h1, h2, h3, g * ⟨_, hO.1⟩, by simpa using hx, (hV g ⟨_, hO.1⟩ trivial trivial hO.2).trans_ne hg⟩
  choose w hw1 hw2 hw3 x hx hx0 using this
  have hQ := isPrimeSet_primesOf U.toSubgroup ((Set.finite_range w).image _)
  have hun : ∀ v ∉ S, ∀ H, Unram2 H v fun a b => c (i a) (i b) := fun v hv H a b j _ _ hj =>
    hJ (i j) ⟨v, hv, hj⟩ j.2 (i a) a.2 (i b) b.2
  obtain ⟨u, hu, huI, h⟩ := hasse_level (ρ := α) (ρ' := α) (B := AddMonoidHom.mul) (D.K_complex.mono hU) (hS.union hQ)
    ⟨⟨hα.tors, fun g a b => hα.apply g (a * b)⟩, hfin, hfin, inferInstance, fun a h => by simpa using h 1,
      fun a h => by simpa using h 1⟩ (fun _ _ _ _ _ => rfl)
    (fun h hh h0 => by
      have h0' : ∀ v ∈ S ∪ primesOf U (Set.range w), ∀ a : U.toSubgroup, (a : 𝔾 p) ∈ v.D → h a = 0 :=
        fun v hv a ha => let ⟨m, hm⟩ := h0 v hv; (hm a ha).trans (sub_self m)
      suffices h = 0 from this ▸ zero_mem _
      by_contra hn
      let k : {h : Z1S α S // h.1 ≠ 0} := ⟨⟨h, hh.1, fun v _ g hg =>
        (em _).elim (fun e => h0' v e g (v.I_le_D hg)) fun e => hh.2 v e g hg⟩, hn⟩
      exact hx0 k (h0' (w k) (.inr ⟨_, ⟨k, rfl⟩, 1, one_mem _, one_smul _ _⟩) _ (hx k)))
    (hc.mem hU _) (fun v hv => hun v (fun e => hv (.inl e)) _)
    (fun v _ => by
      by_cases hv : v ∈ S
      · obtain ⟨b, hb, e⟩ := hloc v hv
        exact ⟨b ∘ i, smoothOn_of_continuous (hb.comp (continuous_subtype_val.subtype_mk _)),
          fun x y hx hy => (e (i x) ⟨hx, x.2⟩ (i y) ⟨hy, y.2⟩).symm⟩
      · exact mem_B2_of_unram hfin.smooth hα.tors (fun _ _ _ => rfl) (hc.mem hU _) (hun v hv _))
  obtain ⟨u', hu', e⟩ := exists_continuous hu
  obtain rfl : u' = u := funext fun x => e x trivial
  obtain ⟨b, hb, k⟩ := exists_extension (D := D) hu'
  refine ⟨_, hQ, ?_, b, ⟨hb, fun x hx y hy => ?_⟩, ?_⟩
  · rintro _ ⟨_, ⟨h, rfl⟩, g, hg, rfl⟩
    exact ⟨(D.good_smul (D.K_le_F (hU hg))).2 (hw1 h), Place.isMoving_smul.2 (hw2 h), hw3 h g⟩
  · rw [k x hx, k y hy, k (x * y) (mul_mem hx hy : x * y ∈ U.toSubgroup.subgroupOf D.K)]
    exact (h ⟨x, hx⟩ ⟨y, hy⟩).symm
  · rintro t ⟨v, hv, ht⟩ htU
    rw [k t htU, k 1 (one_mem _)]
    exact (congrArg u' (one_mul _)).symm.trans (huI v hv 1 ⟨t, htU⟩ ht)

end ArtinSoluble.R.LayerTower
