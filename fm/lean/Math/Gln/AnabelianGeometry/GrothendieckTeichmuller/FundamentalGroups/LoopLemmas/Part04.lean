import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part01
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part08
import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.LoopLemmas.Part11
noncomputable section
open Classical
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas

private theorem exists_multiplicative_retraction {B Q A S : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [CompactSpace B] [T2Space B] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [Group A] [TopologicalSpace A]
    (hB : ∀ U ∈ nhds (1 : B), ∃ V : Subgroup B, V.Normal ∧ IsOpen (V : Set B) ∧ (V : Set B) ⊆ U)
    (p : B →* Q) (hp : Continuous p) (v : B →* A) (hv : Continuous v) (ρ : A →* B) (hρ : Continuous ρ)
    (π : Subgroup Q) (m : B) (c : S → B) (im : ∀ b, p b ∈ π) (fr : Fr π fun x => p (c x))
    (hL : ∀ b, p b = 1 → v b = 1 → b ∈ Subgroup.center B) (hc : ∀ a, ρ a ∈ Subgroup.center B)
    (pρ : ∀ a, p (ρ a) = 1) (vρ : ∀ a, v (ρ a) = a) (pm : p m = 1) (vm : ρ (v m) = m) :
    ∃ s : B → B, Continuous s ∧ (∀ a b, s (a * b) = s a * s b) ∧ (∀ b, p (s b) = 1 ∧ v (s b) = 1) ∧
      (∀ b, p b = 1 → v b = 1 → s b = b) ∧ s m = 1 ∧ ∀ x, s (c x) = 1 := by
  obtain ⟨σ, σm, σc, σv⟩ := Fr_lift fr hB c
  have σ1 : σ 1 = 1 := by
    have := σm 1 π.one_mem 1 π.one_mem
    simpa using this
  have πc : IsClosed (π : Set Q) := by
    rw [fr.1]; exact Subgroup.isClosed_topologicalClosure _
  have pσ : ∀ q ∈ π, p (σ q) = q := by
    let E : Subgroup Q :=
      { carrier := {q | q ∈ π ∧ p (σ q) = q}
        one_mem' := ⟨π.one_mem, by simp [σ1]⟩
        mul_mem' := fun {a b} ha hb => ⟨π.mul_mem ha.1 hb.1, by
          rw [σm a ha.1 b hb.1, map_mul, ha.2, hb.2]⟩
        inv_mem' := fun {a} ha => ⟨π.inv_mem ha.1, by
          have h := σm a ha.1 a⁻¹ (π.inv_mem ha.1)
          rw [mul_inv_cancel, σ1] at h
          rw [eq_inv_of_mul_eq_one_right h.symm, map_inv, ha.2]⟩ }
    have Ec : IsClosed (E : Set Q) :=
      πc.isClosed_eq (hp.comp_continuousOn σc) continuousOn_id
    have : cl (Set.range fun x => p (c x)) ≤ E := by
      refine Subgroup.topologicalClosure_minimal _ ?_ Ec
      rw [Subgroup.closure_le]
      rintro _ ⟨x, rfl⟩
      exact ⟨im _, by rw [σv x]⟩
    intro q hq
    exact (this (fr.1 ▸ hq)).2
  have tc : Continuous fun b => σ (p b) := σc.comp_continuous hp im
  have kc : ∀ z, p z = 1 → z ∈ Subgroup.center B := by
    intro z hz
    have h := hL (z * (ρ (v z))⁻¹) (by simp [hz, pρ]) (by simp [vρ])
    simpa using mul_mem h (hc (v z))
  let d : B → B := fun b => b * (σ (p b))⁻¹
  let e : B → B := fun b => b * (ρ (v b))⁻¹
  have pd : ∀ b, p (d b) = 1 := fun b => by simp [d, pσ _ (im b)]
  have dm : ∀ a b, d (a * b) = d a * d b := by
    intro a b
    have h := Subgroup.mem_center_iff.1 (kc _ (pd b)) (σ (p a))⁻¹
    have : d (a * b) = a * (d b * (σ (p a))⁻¹) := by
      simp only [d, map_mul, σm _ (im a) _ (im b), mul_inv_rev, mul_assoc]
    rw [this, ← h, ← mul_assoc]
  have em : ∀ a b, e (a * b) = e a * e b := by
    intro a b
    have h := Subgroup.mem_center_iff.1 (inv_mem (hc (v a))) (e b)
    have : e (a * b) = a * (e b * (ρ (v a))⁻¹) := by
      simp only [e, map_mul, mul_inv_rev, mul_assoc]
    rw [this, h, ← mul_assoc]
  have dc : Continuous d := continuous_id.mul tc.inv
  have ec : Continuous e := continuous_id.mul (hρ.comp hv).inv
  refine ⟨fun b => e (d b), ec.comp dc, fun a b => by simp only [dm, em], fun b => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [e, map_mul, map_inv, pd, pρ, inv_one, mul_one]
  · simp only [e, map_mul, map_inv, vρ, mul_inv_cancel]
  · intro b h1 h2
    simp [e, d, h1, h2, σ1]
  · simp [e, d, pm, σ1, vm]
  · intro x
    have : σ (p (c x)) = c x := σv x
    simp [e, d, this]

private theorem retraction_mid {H Q A S Z : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [TotallyDisconnectedSpace H]
    [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [T2Space Q]
    [Group A] [TopologicalSpace A] [T2Space A] [Group Z]
    (p : H →* Q) (hp : Continuous p) (v : H →* A) (hv : Continuous v) (ρ : A →* H) (hρ : Continuous ρ)
    (π : Subgroup Q) (m : H) (c : S → H) (im : ∀ b, p b ∈ π) (fr : Fr π fun x => p (c x))
    (L : Subgroup H) (hL : ∀ b, (p b = 1 ∧ v b = 1) ↔ b ∈ L)
    (hc : ∀ C : Subgroup H, IsClosed (C : Set H) → m ∈ C → ∀ a, ρ a ∈ C)
    (vρ : ∀ a, v (ρ a) = a) (pm : p m = 1) (vm : ρ (v m) = m)
    (cen : ∀ g, ∃ u ∈ L, Commute (u⁻¹ * g) m) (θ : H → Z) (hθ : IsContinuousHomOn₂ L θ)
    (inv : ∀ g, ∀ u ∈ L, θ (g * u * g⁻¹) = θ u) :
    ∃ χ : H → Z, (∀ a b, χ (a * b) = χ a * χ b) ∧ IsOpen {x | χ x = 1} ∧ (∀ u ∈ L, χ u = θ u) ∧
      χ m = 1 ∧ ∀ x, χ (c x) = 1 := by
  have θ1 : θ 1 = 1 := by
    have := hθ.1 1 L.one_mem 1 L.one_mem
    simpa using this
  have θi : ∀ a ∈ L, θ a⁻¹ = (θ a)⁻¹ := by
    intro a ha
    have h := hθ.1 a ha a⁻¹ (L.inv_mem ha)
    rw [mul_inv_cancel, θ1] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have Ln : ∀ g, ∀ u ∈ L, g * u * g⁻¹ ∈ L := by
    intro g u hu
    have := (hL u).2 hu
    exact (hL _).1 (by simp [this.1, this.2])
  have Lc : IsClosed (L : Set H) := by
    have : (L : Set H) = {b | p b = 1} ∩ {b | v b = 1} := Set.ext fun b => (hL b).symm
    rw [this]
    exact (isClosed_eq hp continuous_const).inter (isClosed_eq hv continuous_const)
  obtain ⟨K, hK⟩ : ∃ K : Subgroup H, ∀ u, u ∈ K ↔ u ∈ L ∧ θ u = 1 :=
    ⟨{ carrier := {u | u ∈ L ∧ θ u = 1}
       one_mem' := ⟨L.one_mem, θ1⟩
       mul_mem' := fun {a b} ha hb => ⟨L.mul_mem ha.1 hb.1, by
         rw [hθ.1 a ha.1 b hb.1, ha.2, hb.2, mul_one]⟩
       inv_mem' := fun {a} ha => ⟨L.inv_mem ha.1, by rw [θi a ha.1, ha.2, inv_one]⟩ },
     fun _ => Iff.rfl⟩
  have Kn : K.Normal := ⟨fun u hu g => by
    rw [hK] at hu ⊢
    exact ⟨Ln g u hu.1, by rw [inv g u hu.1, hu.2]⟩⟩
  have Kc : IsClosed (K : Set H) := by
    have h1 : ((K.subgroupOf L : Subgroup L) : Set L) = {x : L | θ x = 1} := by
      ext x; simp [Subgroup.mem_subgroupOf, hK]
    have h2 : IsClosed ((K.subgroupOf L : Subgroup L) : Set L) :=
      Subgroup.isClosed_of_isOpen _ (h1 ▸ hθ.2)
    have h3 := Lc.isClosedEmbedding_subtypeVal.isClosedMap _ h2
    convert h3 using 1
    ext x
    exact ⟨fun hx => ⟨⟨x, ((hK x).1 hx).1⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩
  let q : H →* H ⧸ K := QuotientGroup.mk' K
  have qc : Continuous q := QuotientGroup.continuous_mk
  have qs : Function.Surjective q := QuotientGroup.mk'_surjective K
  have q1 : ∀ x, q x = 1 ↔ x ∈ K := fun x => QuotientGroup.eq_one_iff x
  let pb : H ⧸ K →* Q := QuotientGroup.lift K p fun x hx => ((hL x).2 ((hK x).1 hx).1).1
  let vb : H ⧸ K →* A := QuotientGroup.lift K v fun x hx => ((hL x).2 ((hK x).1 hx).1).2
  have pq : ∀ x, pb (q x) = p x := fun _ => rfl
  have vq : ∀ x, vb (q x) = v x := fun _ => rfl
  have pbc : Continuous pb := (QuotientGroup.isQuotientMap_mk K).continuous_iff.2 hp
  have vbc : Continuous vb := (QuotientGroup.isQuotientMap_mk K).continuous_iff.2 hv
  have Lz : ∀ u ∈ L, q u ∈ Subgroup.center (H ⧸ K) := by
    intro u hu
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨g, rfl⟩ := qs g
    have h : q (g * u * g⁻¹ * u⁻¹) = 1 := (q1 _).2 ((hK _).2 ⟨L.mul_mem (Ln g u hu) (L.inv_mem hu), by
      rw [hθ.1 _ (Ln g u hu) _ (L.inv_mem hu), inv g u hu, θi u hu, mul_inv_cancel]⟩)
    simp only [map_mul, map_inv] at h
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  have mz : q m ∈ Subgroup.center (H ⧸ K) := by
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨g, rfl⟩ := qs g
    obtain ⟨u, hu, h⟩ := cen g
    have h1 : Commute (q u) (q m) := (Subgroup.mem_center_iff.1 (Lz u hu) _).symm
    have h2 := h1.mul_left (h.map q)
    rw [← map_mul, mul_inv_cancel_left] at h2
    exact h2
  have zc : IsClosed (Subgroup.center (H ⧸ K) : Set (H ⧸ K)) := by
    have : (Subgroup.center (H ⧸ K) : Set (H ⧸ K)) = ⋂ g, {z | g * z = z * g} := by
      ext z; simp only [SetLike.mem_coe, Subgroup.mem_center_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [this]
    exact isClosed_iInter fun g => isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨s, sc, sm, sL, sI, s1, s2⟩ := exists_multiplicative_retraction (exists_open_normal_subset_nhds_one_quotient of_profinite K Kc) pb pbc vb vbc
    (q.comp ρ) (qc.comp hρ) π (q m) (fun x => q (c x))
    (fun b => by obtain ⟨b, rfl⟩ := qs b; exact im b) fr
    (fun b h1 h2 => by obtain ⟨b, rfl⟩ := qs b; exact Lz b ((hL b).1 ⟨h1, h2⟩))
    (hc ((Subgroup.center _).comap q) (zc.preimage qc) mz)
    (hc p.ker (isClosed_eq hp continuous_const) pm) vρ pm (congrArg q vm)
  choose o ho using qs
  have wd : ∀ u ∈ L, θ (o (q u)) = θ u := by
    intro u hu
    have h : u⁻¹ * o (q u) ∈ K := (q1 _).1 (by simp [ho])
    have h2 := hθ.1 u hu _ ((hK _).1 h).1
    rwa [mul_inv_cancel_left, ((hK _).1 h).2, mul_one] at h2
  have oL : ∀ b, o (s b) ∈ L := fun b => (hL _).1 (by rw [← pq, ← vq, ho]; exact sL b)
  have w1 : θ (o 1) = 1 := by
    have := wd 1 L.one_mem
    rwa [map_one, θ1] at this
  refine ⟨fun g => θ (o (s (q g))), fun a b => ?_, ?_, fun u hu => ?_, ?_, fun x => ?_⟩
  · show θ _ = θ _ * θ _
    rw [← hθ.1 _ (oL _) _ (oL _), ← wd _ (L.mul_mem (oL _) (oL _)), map_mul, map_mul, ho, ho, sm]
  · obtain ⟨U, Uo, hU⟩ := isOpen_induced_iff.1 hθ.2
    have hU' : ∀ u ∈ L, u ∈ U ↔ θ u = 1 := fun u hu => Set.ext_iff.1 hU ⟨u, hu⟩
    have h1 : IsOpen (q '' U) := QuotientGroup.isOpenMap_coe U Uo
    convert h1.preimage (sc.comp qc) using 1
    ext g
    constructor
    · intro h
      exact ⟨_, (hU' _ (oL _)).2 h, ho _⟩
    · rintro ⟨u, hu, h⟩
      have h : q u = s (q g) := h
      have uL : u ∈ L := (hL _).1 (by rw [← pq, ← vq, h]; exact sL _)
      show θ (o (s (q g))) = 1
      rw [← h, wd u uL]
      exact (hU' u uL).1 hu
  · show θ _ = _
    rw [sI (q u) ((hL u).2 hu).1 ((hL u).2 hu).2, wd u hu]
  · show θ _ = _
    rw [s1, w1]
  · show θ _ = _
    rw [s2, w1]

theorem A3_holds : A3 := by
  intro G Q A _ _ _ S _ P Th m c pr π v ρ N θ _ Tc hm hc hS hθ inv
  have : T2Space A := T2Space.of_injective_continuous
    (Function.LeftInverse.injective (g := v) fun a => (hS.rm a).2) (map_continuous ρ)
  have : CompactSpace Th := isCompact_iff_compactSpace.1 Tc.isCompact
  have hcl : ∀ C : Subgroup G, IsClosed (C : Set G) → m ∈ C → ∀ a, ρ a ∈ C := fun C h1 h2 a =>
    Subgroup.topologicalClosure_minimal _ (by simpa using h2) h1 (hS.rm a).1
  obtain ⟨χ, h1, h2, h3, h4, h5⟩ := retraction_mid (H := Th) (pr.toMonoidHom.comp Th.subtype)
    ((map_continuous pr).comp continuous_subtype_val) (v.toMonoidHom.comp Th.subtype)
    ((map_continuous v).comp continuous_subtype_val)
    (ρ.toMonoidHom.codRestrict Th (hcl Th Tc hm)) ((map_continuous ρ).subtype_mk _)
    π ⟨m, hm⟩ (fun x : S => ⟨c (some x), hc _⟩) (fun b => hS.im b b.2) hS.fr (P.subgroupOf Th)
    (fun b => hS.ker b b.2)
    (fun C hC hmC a => by
      obtain ⟨y, hy, h⟩ := hcl (C.map Th.subtype)
        (Tc.isClosedEmbedding_subtypeVal.isClosedMap _ hC) ⟨_, hmC, rfl⟩ a
      have : y = ρ.toMonoidHom.codRestrict Th (hcl Th Tc hm) a := Subtype.ext h
      exact this ▸ hy)
    (fun a => (hS.rm a).2) hS.pm (Subtype.ext hS.vm)
    (fun g => by
      obtain ⟨u, hu, h⟩ := hS.cen g g.2
      exact ⟨⟨u, hu.1⟩, hu.2, Subtype.ext h⟩)
    (fun g => θ g)
    ⟨fun a ha b hb => hθ.1 a ⟨a.2, ha⟩ b ⟨b.2, hb⟩,
      hθ.2.preimage (f := fun x : P.subgroupOf Th => (⟨x.1.1, x.1.2, x.2⟩ : ↥(Th ⊓ P)))
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
    (fun g u hu => inv g g.2 u ⟨u.2, hu⟩)
  refine ⟨fun g => if h : g ∈ Th then χ ⟨g, h⟩ else 1, ⟨fun a ha b hb => ?_, ?_⟩,
    fun u hu => ?_, ?_, fun x => ?_⟩
  · simp only [dif_pos ha, dif_pos hb, dif_pos (Th.mul_mem ha hb)]
    exact h1 ⟨a, ha⟩ ⟨b, hb⟩
  · convert h2 using 3 with x
    simp only [dif_pos x.2]
  · have hu1 : u ∈ Th := hu.1
    simp only [dif_pos hu1]
    exact h3 ⟨u, hu1⟩ hu.2
  · simp only [dif_pos hm]; exact h4
  · simp only [dif_pos (hc (some x))]; exact h5 x
end PadicSections.GrothendieckTeichmullerTheory.ProfiniteLoopLemmas
