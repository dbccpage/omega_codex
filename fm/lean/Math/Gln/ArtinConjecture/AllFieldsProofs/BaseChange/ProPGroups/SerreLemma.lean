import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ProPGroupOfLevel
open Subgroup
open scoped commutatorElement
variable {Γ : Type} [Group Γ]

def commutatorProd {r : ℕ} (a x : Fin r → Γ) : Γ := (List.ofFn fun i => ⁅a i, x i⁆).prod

theorem map_commutatorProd {H : Type} [Group H] (f : Γ →* H) {r : ℕ} (a x : Fin r → Γ) :
    f (commutatorProd a x) = commutatorProd (f ∘ a) (f ∘ x) := by
  simp [commutatorProd, map_list_prod, List.map_ofFn, Function.comp_def, map_commutatorElement]

theorem commutatorProd_one {r : ℕ} (a : Fin r → Γ) : commutatorProd a 1 = 1 := by
  simp [commutatorProd, List.prod_eq_one]

theorem commutatorProd_mul : ∀ {r : ℕ} (a x y : Fin r → Γ), (∀ i, ⁅a i, y i⁆ ∈ center Γ) →
    commutatorProd a (x * y) = commutatorProd a x * commutatorProd a y
  | 0, _, _, _, _ => by simp [commutatorProd]
  | r + 1, a, x, y, h => by
    have ih := commutatorProd_mul (fun i => a i.succ) (fun i => x i.succ) (fun i => y i.succ) fun i => h i.succ
    have e (z : Fin (r + 1) → Γ) : commutatorProd a z = ⁅a 0, z 0⁆ * commutatorProd (fun i => a i.succ) (fun i => z i.succ) := by
      simp [commutatorProd, List.ofFn_succ]
    have hc := mem_center_iff.1 (h 0)
    have e0 : ⁅a 0, x 0 * y 0⁆ = ⁅a 0, x 0⁆ * ⁅a 0, y 0⁆ := by
      have : ⁅a 0, x 0 * y 0⁆ = ⁅a 0, x 0⁆ * (x 0 * ⁅a 0, y 0⁆ * (x 0)⁻¹) := by
        simp only [commutatorElement_def]; group
      rw [this, hc (x 0), mul_inv_cancel_right]
    rw [e, e x, e y, Pi.mul_apply, e0, show (fun i => (x * y) (Fin.succ i)) = (fun i => x i.succ) * fun i => y i.succ from rfl, ih]
    simp only [mul_assoc]
    rw [← mul_assoc ⁅a 0, y 0⁆, ← hc, mul_assoc]

theorem commutatorProd_single : ∀ {r : ℕ} (a : Fin r → Γ) (i : Fin r) (y : Γ), commutatorProd a (Pi.mulSingle i y) = ⁅a i, y⁆
  | 0, _, i, _ => i.elim0
  | r + 1, a, i, y => by
    induction i using Fin.cases with
    | zero => simp [commutatorProd, List.ofFn_succ, Pi.mulSingle_eq_of_ne, Fin.succ_ne_zero, List.prod_eq_one]
    | succ i =>
      have : (fun j : Fin r => (Pi.mulSingle i.succ y : Fin (r + 1) → Γ) j.succ) = Pi.mulSingle i y := by
        funext j
        by_cases h : j = i
        · subst h; simp
        · simp [h, Pi.mulSingle_eq_of_ne]
      have ih := commutatorProd_single (fun j => a j.succ) i y
      rw [← this] at ih
      simp only [commutatorProd] at ih ⊢
      simp [List.ofFn_succ, ih, Pi.mulSingle_eq_of_ne, (Fin.succ_ne_zero i).symm]

theorem serre_step {r : ℕ} (a : Fin r → Γ) (ha : Subgroup.closure (Set.range a) = ⊤) (Z : Subgroup Γ)
    (hZ : ∀ y ∈ Z, ∀ g : Γ, ⁅g, y⁆ ∈ center Γ) {c : Γ} (hc : c ∈ ⁅Z, (⊤ : Subgroup Γ)⁆) (x : Fin r → Γ) :
    ∃ x', commutatorProd a x' = commutatorProd a x * c := by
  let R : Subgroup Γ :=
    { carrier := {c | ∃ y : Fin r → Γ, (∀ i, y i ∈ Z) ∧ commutatorProd a y = c}
      one_mem' := ⟨1, fun _ => Z.one_mem, commutatorProd_one a⟩
      mul_mem' := by
        rintro _ _ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
        exact ⟨y * z, fun i => Z.mul_mem (hy i) (hz i), commutatorProd_mul a y z fun i => hZ _ (hz i) _⟩
      inv_mem' := by
        rintro _ ⟨y, hy, rfl⟩
        refine ⟨y⁻¹, fun i => Z.inv_mem (hy i), eq_inv_of_mul_eq_one_right ?_⟩
        rw [← commutatorProd_mul a y y⁻¹ fun i => hZ _ (Z.inv_mem (hy i)) _, mul_inv_cancel, commutatorProd_one] }
  have gen : ∀ y ∈ Z, ∀ g : Γ, ⁅g, y⁆ ∈ R := by
    intro y hy g
    have hg : g ∈ Subgroup.closure (Set.range a) := by rw [ha]; trivial
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨i, rfl⟩ := hg
      refine ⟨Pi.mulSingle i y, fun j => ?_, commutatorProd_single a i y⟩
      rw [Pi.mulSingle_apply]; split_ifs
      exacts [hy, Z.one_mem]
    | one => simp
    | mul u v _ _ hu hv =>
      have e : ⁅u * v, y⁆ = u * ⁅v, y⁆ * u⁻¹ * ⁅u, y⁆ := by simp only [commutatorElement_def]; group
      rw [e, (mem_center_iff.1 (hZ y hy v)) u, mul_inv_cancel_right]
      exact R.mul_mem hv hu
    | inv u _ hu =>
      have e : ⁅u⁻¹, y⁆ = u⁻¹ * ⁅u, y⁆⁻¹ * u := by simp only [commutatorElement_def]; group
      rw [e, (mem_center_iff.1 ((center Γ).inv_mem (hZ y hy u))) u⁻¹, inv_mul_cancel_right]
      exact R.inv_mem hu
  have hR : ⁅Z, (⊤ : Subgroup Γ)⁆ ≤ R := commutator_le.2 fun y hy g _ => by
    rw [← commutatorElement_inv]; exact R.inv_mem (gen y hy g)
  obtain ⟨y, hy, rfl⟩ := hR hc
  exact ⟨x * y, commutatorProd_mul a x y fun i => hZ _ (hy i) _⟩

theorem serre_nilpotent [Group.IsNilpotent Γ] {r : ℕ} (a : Fin r → Γ) (ha : Subgroup.closure (Set.range a) = ⊤)
    {d : Γ} (hd : d ∈ commutator Γ) : ∃ x, commutatorProd a x = d := by
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.1 ‹Group.IsNilpotent Γ›
  suffices ∀ k, ∃ x, (commutatorProd a x)⁻¹ * d ∈ (⊤ : Subgroup Γ).lowerCentralSeries (k + 1) by
    obtain ⟨x, hx⟩ := this n
    have hle : (⊤ : Subgroup Γ).lowerCentralSeries (n + 1) ≤ ⊥ := by
      show ⁅(⊤ : Subgroup Γ).lowerCentralSeries n, ⊤⁆ ≤ ⊥
      rw [hn]; exact commutator_le_left ⊥ ⊤
    exact ⟨x, inv_mul_eq_one.1 (mem_bot.1 (hle hx))⟩
  intro k
  induction k with
  | zero => exact ⟨1, by rw [commutatorProd_one, inv_one, one_mul]; exact hd⟩
  | succ k ih =>
    obtain ⟨x, hx⟩ := ih
    let q := QuotientGroup.mk' ((⊤ : Subgroup Γ).lowerCentralSeries (k + 2))
    have hs : Function.Surjective q := QuotientGroup.mk'_surjective _
    have hq : Subgroup.closure (Set.range (q ∘ a)) = ⊤ := by
      rw [Set.range_comp, ← MonoidHom.map_closure, ha, map_top_of_surjective q hs]
    have hZ : ∀ y ∈ ((⊤ : Subgroup Γ).lowerCentralSeries k).map q, ∀ g : Γ ⧸ (⊤ : Subgroup Γ).lowerCentralSeries (k + 2), ⁅g, y⁆ ∈ center _ := by
      rintro _ ⟨y, hy, rfl⟩ g'
      obtain ⟨g, rfl⟩ := hs g'
      have h1 : ⁅g, y⁆ ∈ (⊤ : Subgroup Γ).lowerCentralSeries (k + 1) := by
        rw [← commutatorElement_inv]; exact inv_mem (commutator_mem_commutator hy (mem_top g))
      refine mem_center_iff.2 fun h' => ?_
      obtain ⟨h, rfl⟩ := hs h'
      rw [← map_commutatorElement]
      refine (commutatorElement_eq_one_iff_mul_comm.1 ?_).symm
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).2 (commutator_mem_commutator h1 (mem_top h))
    have hc : q ((commutatorProd a x)⁻¹ * d) ∈ ⁅((⊤ : Subgroup Γ).lowerCentralSeries k).map q, (⊤ : Subgroup _)⁆ := by
      rw [← map_top_of_surjective q hs, ← Subgroup.map_commutator]; exact mem_map_of_mem q hx
    obtain ⟨x', hx'⟩ := serre_step (q ∘ a) hq _ hZ hc (q ∘ x)
    choose z hz using fun i => hs (x' i)
    refine ⟨z, (QuotientGroup.eq_one_iff _).1 ?_⟩
    show q ((commutatorProd a z)⁻¹ * d) = 1
    rw [map_mul, map_inv, map_commutatorProd, show q ∘ z = x' from funext hz, hx', ← map_commutatorProd, ← map_mul,
      mul_inv_cancel_left, inv_mul_cancel]

variable {G : Type} [Group G] [TopologicalSpace G]

theorem exists_mem_of_dense [IsTopologicalGroup G] {H : Subgroup G} (h : H.topologicalClosure = ⊤) {U : Set G}
    (hU : IsOpen U) {g : G} (hg : g ∈ U) : ∃ z ∈ H, z ∈ U := by
  have : g ∈ _root_.closure (H : Set G) := by
    rw [← topologicalClosure_coe, h]; trivial
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff.1 this U hU hg
  exact ⟨z, hz', hz⟩

theorem isOpen_sup [IsTopologicalGroup G] {W P : Subgroup G} (h : IsOpen (W : Set G)) : IsOpen ((W ⊔ P : Subgroup G) : Set G) :=
  isOpen_mono le_sup_left h

variable (p : ℕ) [Fact p.Prime] [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G] [T2Space G]
  (P : Subgroup G) [P.Normal]

def IsProP : Prop := ∀ U : Subgroup G, U.Normal → IsOpen (U : Set G) → P ≤ U → ∃ n, ∀ g, g ^ p ^ n ∈ U

variable {p P} {r : ℕ} {a : Fin r → G}

theorem exists_commutatorProd (hP : IsClosed (P : Set G)) (hp : IsProP p P)
    (ha : (Subgroup.closure (Set.range a) ⊔ P).topologicalClosure = ⊤) {d : G} (hd : d ∈ commutator G) :
    ∃ x : Fin r → G, ∃ q ∈ P, commutatorProd a x * q = d := by
  classical
  let X : Set G := Set.range fun z : (Fin r → G) × P => commutatorProd a z.1 * z.2
  have hX : IsClosed X := by
    have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
    have hc : Continuous fun x : Fin r → G => commutatorProd a x := by
      unfold commutatorProd
      simp only [List.ofFn_eq_map, commutatorElement_def]
      exact continuous_list_prod _ fun i _ => by fun_prop
    exact (isCompact_range ((hc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))).isClosed
  by_contra hne
  have hdX : d ∉ X := fun ⟨⟨x, q⟩, e⟩ => hne ⟨x, q, q.2, e⟩
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hX.isOpen_compl.preimage (continuous_const_mul d)) (show d * 1 ∉ X by rwa [mul_one])
  let N : Subgroup G := W.toSubgroup ⊔ P
  have hNo : IsOpen (N : Set G) := isOpen_sup W.isOpen'
  have : W.toSubgroup.Normal := W.isNormal'
  have hNn : N.Normal := sup_normal _ _
  have : Finite (G ⧸ N) := N.quotient_finite_of_isOpen hNo
  obtain ⟨n, hn⟩ := hp N hNn hNo le_sup_right
  have hpg : IsPGroup p (G ⧸ N) := fun u => by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective u
    exact ⟨n, (QuotientGroup.eq_one_iff _).2 (hn g)⟩
  have := hpg.isNilpotent
  let q := QuotientGroup.mk' N
  have hq : Subgroup.closure (Set.range (q ∘ a)) = ⊤ := by
    refine eq_top_iff.2 fun u _ => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N u
    obtain ⟨z, hz, e⟩ := exists_mem_of_dense ha (U := (g⁻¹ * ·) ⁻¹' (N : Set G))
      (hNo.preimage (continuous_const_mul _)) (g := g) (by simp)
    have : q g = q z := QuotientGroup.eq.2 e
    have hm : (Subgroup.closure (Set.range a) ⊔ P).map q ≤ Subgroup.closure (Set.range (q ∘ a)) := by
      rw [Subgroup.map_sup, MonoidHom.map_closure, ← Set.range_comp, (map_eq_bot_iff P).2 (by rw [QuotientGroup.ker_mk']; exact le_sup_right)]
      simp
    rw [show q g = q z from this]; exact hm (mem_map_of_mem q hz)
  obtain ⟨x', hx'⟩ := serre_nilpotent (q ∘ a) hq (d := q d)
    (by
      have := mem_map_of_mem q hd
      rw [_root_.commutator_def, Subgroup.map_commutator] at this
      exact commutator_mono le_top le_top this)
  choose x hx using fun i => QuotientGroup.mk'_surjective N (x' i)
  have : (commutatorProd a x)⁻¹ * d ∈ N := (QuotientGroup.eq_one_iff _).1 (by
    show q ((commutatorProd a x)⁻¹ * d) = 1
    rw [map_mul, map_inv, map_commutatorProd, show q ∘ x = x' from funext hx, hx', inv_mul_cancel])
  rw [show N = P ⊔ W.toSubgroup from sup_comm _ _, ← SetLike.mem_coe, mul_normal] at this
  obtain ⟨u, hu, w, hw, e⟩ := this
  refine hW (W.toSubgroup.inv_mem hw) ⟨(x, ⟨u, hu⟩), ?_⟩
  simp only at e ⊢
  rw [eq_mul_inv_iff_mul_eq, mul_assoc, e, mul_inv_cancel_left]

theorem isClosed_sup_commutator (hP : IsClosed (P : Set G)) (hp : IsProP p P)
    (ha : (Subgroup.closure (Set.range a) ⊔ P).topologicalClosure = ⊤) :
    IsClosed ((P ⊔ commutator G : Subgroup G) : Set G) := by
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP.isCompact
  have e : ((P ⊔ commutator G : Subgroup G) : Set G) = Set.range fun z : (Fin r → G) × P => commutatorProd a z.1 * z.2 := by
    ext g; constructor
    · intro hg
      rw [sup_comm, mul_normal] at hg
      obtain ⟨d, hd, q, hq, rfl⟩ := hg
      obtain ⟨x, u, hu, rfl⟩ := exists_commutatorProd hP hp ha hd
      exact ⟨(x, ⟨u * q, P.mul_mem hu hq⟩), (mul_assoc _ _ _).symm⟩
    · rintro ⟨⟨x, q⟩, rfl⟩
      refine mul_mem (le_sup_right (a := P) (b := commutator G) ?_) (le_sup_left (a := P) q.2)
      refine list_prod_mem ?_
      simp only [List.forall_mem_ofFn_iff]
      exact fun i => commutator_mem_commutator (mem_top _) (mem_top _)
  rw [e]
  have hc : Continuous fun x : Fin r → G => commutatorProd a x := by
    unfold commutatorProd
    simp only [List.ofFn_eq_map, commutatorElement_def]
    exact continuous_list_prod _ fun i _ => by fun_prop
  exact (isCompact_range ((hc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd))).isClosed

theorem isOpen_of_pow (hP : IsClosed (P : Set G)) (hp : IsProP p P)
    (ha : (Subgroup.closure (Set.range a) ⊔ P).topologicalClosure = ⊤) (H : Subgroup G) (hPH : P ≤ H)
    (hc : ∀ g h : G, ⁅g, h⁆ ∈ H) (hpow : ∀ g : G, g ^ p ∈ H) : IsOpen (H : Set G) := by
  have hDc := isClosed_sup_commutator hP hp ha
  set D : Subgroup G := P ⊔ commutator G with hD
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc.isCompact
  let _ : CommGroup (G ⧸ D) :=
    { (inferInstance : Group (G ⧸ D)) with
      mul_comm := fun u v => by
        induction u using QuotientGroup.induction_on with | _ u => ?_
        induction v using QuotientGroup.induction_on with | _ v => ?_
        refine QuotientGroup.eq.2 (le_sup_right (a := P) ?_)
        have : (u * v)⁻¹ * (v * u) = ⁅v⁻¹, u⁻¹⁆ := by simp only [commutatorElement_def]; group
        rw [this]; exact commutator_mem_commutator (mem_top _) (mem_top _) }
  let E : Subgroup G := (powMonoidHom p : G ⧸ D →* G ⧸ D).range.comap (QuotientGroup.mk' D)
  have hEH : E ≤ H := by
    intro g hg
    obtain ⟨u, hu⟩ := hg
    induction u using QuotientGroup.induction_on with | _ u => ?_
    have : (u ^ p)⁻¹ * g ∈ D := QuotientGroup.eq.1 hu
    have hDH : D ≤ H := sup_le hPH (commutator_le.2 fun g _ h _ => hc g h)
    simpa using H.mul_mem (hpow u) (hDH this)
  have hE : IsClosed (E : Set G) := by
    have e : (E : Set G) = Set.range fun z : G × D => z.1 ^ p * z.2 := by
      ext g; constructor
      · rintro ⟨u, hu⟩
        induction u using QuotientGroup.induction_on with | _ u => ?_
        exact ⟨(u, ⟨(u ^ p)⁻¹ * g, QuotientGroup.eq.1 hu⟩), mul_inv_cancel_left _ _⟩
      · rintro ⟨⟨u, d⟩, rfl⟩
        exact ⟨u, QuotientGroup.eq.2 (by simp)⟩
    rw [e]
    exact (isCompact_range ((continuous_fst.pow p).mul (continuous_subtype_val.comp continuous_snd))).isClosed
  have hEn : E.Normal := Normal.comap inferInstance _
  let _ : CommGroup (G ⧸ E) :=
    { (inferInstance : Group (G ⧸ E)) with
      mul_comm := fun u v => by
        induction u using QuotientGroup.induction_on with | _ u => ?_
        induction v using QuotientGroup.induction_on with | _ v => ?_
        refine QuotientGroup.eq.2 ?_
        refine ⟨1, ?_⟩
        rw [map_one]; symm
        refine (QuotientGroup.eq_one_iff _).2 (le_sup_right (a := P) ?_)
        have : (u * v)⁻¹ * (v * u) = ⁅v⁻¹, u⁻¹⁆ := by simp only [commutatorElement_def]; group
        rw [this]; exact commutator_mem_commutator (mem_top _) (mem_top _) }
  let T : Subgroup (G ⧸ E) := Subgroup.closure (Set.range (QuotientGroup.mk' E ∘ a))
  have : Group.FG T := (Group.fg_iff_subgroup_fg T).2 ((Subgroup.fg_iff T).2 ⟨_, rfl, Set.finite_range _⟩)
  have : Finite T := by
    refine CommGroup.finite_of_fg_isMulTorsion T fun t => isOfFinOrder_iff_pow_eq_one.2 ⟨p, (Fact.out : p.Prime).pos, ?_⟩
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (t : G ⧸ E)
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, OneMemClass.coe_one, ← hg]
    exact (QuotientGroup.eq_one_iff _).2 ⟨g, rfl⟩
  have hT : IsClosed ((T.comap (QuotientGroup.mk' E) : Subgroup G) : Set G) := by
    have : ((T.comap (QuotientGroup.mk' E) : Subgroup G) : Set G) =
        ⋃ t : T, (t.1.out⁻¹ * ·) ⁻¹' (E : Set G) := by
      ext g
      simp only [Set.mem_iUnion, Set.mem_preimage, SetLike.mem_coe, ← QuotientGroup.eq, QuotientGroup.out_eq']
      exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨t, e⟩ => by
        show (g : G ⧸ E) ∈ T
        rw [← e]; exact t.2⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun t => hE.preimage (continuous_const_mul _)
  have hT' : T.comap (QuotientGroup.mk' E) = ⊤ := by
    refine eq_top_iff.2 (ha ▸ topologicalClosure_minimal _ (sup_le ((Subgroup.closure_le _).2 ?_) ?_) hT)
    · rintro _ ⟨i, rfl⟩; exact Subgroup.subset_closure ⟨i, rfl⟩
    · intro g hg
      show (g : G ⧸ E) ∈ T
      rw [(QuotientGroup.eq_one_iff g).2 (mem_comap.2 (MonoidHom.mem_range.2 ⟨1, by
        rw [map_one]; exact ((QuotientGroup.eq_one_iff g).2 (le_sup_left (b := commutator G) hg)).symm⟩))]
      exact T.one_mem
  have : Finite (G ⧸ E) := Finite.of_surjective ((↑) : T → G ⧸ E) fun u => by
    induction u using QuotientGroup.induction_on with | _ u => ?_
    exact ⟨⟨_, (hT' ▸ mem_top u : u ∈ T.comap (QuotientGroup.mk' E))⟩, rfl⟩
  have : E.FiniteIndex := finiteIndex_of_finite_quotient
  exact isOpen_mono hEH (E.isOpen_of_isClosed_of_finiteIndex hE)

theorem isOpen_step (hP : IsClosed (P : Set G)) (hp : IsProP p P)
    (ha : (Subgroup.closure (Set.range a) ⊔ P).topologicalClosure = ⊤) {K H : Subgroup G} (hK : IsOpen (K : Set G))
    (hPK : P ≤ K) (hPH : P ≤ H) (hHK : H ≤ K) (hc : ∀ g ∈ K, ∀ h ∈ K, ⁅g, h⁆ ∈ H) (hpow : ∀ g ∈ K, g ^ p ∈ H) :
    IsOpen (H : Set G) := by
  have hKc : IsClosed (K : Set G) := K.isClosed_of_isOpen hK
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc.isCompact
  have : K.FiniteIndex := by
    have := K.quotient_finite_of_isOpen hK
    exact finiteIndex_of_finite_quotient
  let Γ0 := Subgroup.closure (Set.range a)
  have : Group.FG Γ0 := (Group.fg_iff_subgroup_fg Γ0).2 ((Subgroup.fg_iff Γ0).2 ⟨_, rfl, Set.finite_range _⟩)
  obtain ⟨s, hs⟩ := (Subgroup.fg_iff _).1 ((Group.fg_iff_subgroup_fg _).1 (Subgroup.fg_of_index_ne_zero (K.subgroupOf Γ0)))
  obtain ⟨m, f, hf⟩ := hs.2.fin_param
  have hfK : ∀ i, (f i : G) ∈ K := fun i => mem_subgroupOf.1 (hs.1 ▸ Subgroup.subset_closure (hf.2 ▸ Set.mem_range_self i))
  let b : Fin m → K := fun i => ⟨f i, hfK i⟩
  have hb : (Subgroup.closure (Set.range b) ⊔ P.subgroupOf K).topologicalClosure = ⊤ := by
    have hle : ∀ z ∈ Γ0, ∀ hz : z ∈ K, (⟨z, hz⟩ : K) ∈ Subgroup.closure (Set.range b) := by
      intro z hz hzK
      have h1 : (⟨z, hz⟩ : Γ0) ∈ Subgroup.closure (Set.range f) := by rw [hf.2, hs.1]; exact hzK
      have h2 : (⟨z, hz⟩ : Γ0).1 ∈ (Subgroup.closure (Set.range f)).map Γ0.subtype := mem_map_of_mem _ h1
      rw [MonoidHom.map_closure, ← Set.range_comp,
        show Γ0.subtype ∘ f = K.subtype ∘ b from rfl, Set.range_comp, ← MonoidHom.map_closure] at h2
      obtain ⟨y, hy, e⟩ := h2
      rwa [show (⟨z, hzK⟩ : K) = y from Subtype.ext e.symm]
    rw [eq_top_iff]; intro g _
    rw [← SetLike.mem_coe, topologicalClosure_coe, mem_closure_iff]
    intro U hU hgU
    obtain ⟨z, hz, hzU⟩ := exists_mem_of_dense ha (hK.isOpenMap_subtype_val U hU) ⟨g, hgU, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hzU
    rw [← SetLike.mem_coe, mul_normal] at hz
    obtain ⟨γ, hγ, q, hq, e⟩ := hz
    have hγK : γ ∈ K := by
      have := K.mul_mem u.2 (K.inv_mem (hPK hq))
      rwa [← show γ * q = u from e, mul_inv_cancel_right] at this
    refine ⟨u, hu, ?_⟩
    have : u = (⟨γ, hγK⟩ : K) * ⟨q, hPK hq⟩ := Subtype.ext e.symm
    rw [this]
    exact mul_mem_sup (hle γ hγ hγK) hq
  have hp' : IsProP p (P.subgroupOf K) := by
    intro U _ hU hPU
    let U' := U.map K.subtype
    have hU' : IsOpen (U' : Set G) := hK.isOpenMap_subtype_val _ hU
    have : U'.FiniteIndex := by
      have := U'.quotient_finite_of_isOpen hU'
      exact finiteIndex_of_finite_quotient
    have ho : IsOpen (U'.normalCore : Set G) := U'.normalCore.isOpen_of_isClosed_of_finiteIndex (by
      have : (U'.normalCore : Set G) = ⋂ g : G, (fun u => g * u * g⁻¹) ⁻¹' (U' : Set G) := by
        ext u; simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]; rfl
      rw [this]
      exact isClosed_iInter fun g => (U'.isClosed_of_isOpen hU').preimage (by fun_prop))
    obtain ⟨n, hn⟩ := hp _ U'.normalCore_normal ho (normal_le_normalCore.2 fun q hq => ⟨⟨q, hPK hq⟩, hPU hq, rfl⟩)
    refine ⟨n, fun g => ?_⟩
    obtain ⟨u, hu, e⟩ := U'.normalCore_le (hn g)
    rwa [show g ^ p ^ n = u from Subtype.ext e.symm]
  have := isOpen_of_pow (G := K) (P := P.subgroupOf K) (hP.preimage continuous_subtype_val) hp' hb
    (H.subgroupOf K) (fun g hg => hPH hg) (fun g h => hc g g.2 h h.2) (fun g => hpow g g.2)
  have e := hK.isOpenMap_subtype_val _ this
  convert e using 1
  ext g; exact ⟨fun hg => ⟨⟨g, hHK hg⟩, hg, rfl⟩, fun ⟨u, hu, e⟩ => e ▸ hu⟩

end ArtinAllFieldsProofs.ProPGroupOfLevel
