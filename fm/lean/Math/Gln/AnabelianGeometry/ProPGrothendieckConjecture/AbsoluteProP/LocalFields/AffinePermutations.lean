import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFieldSteps

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup

theorem c2_eq {X Y : Type} [TopologicalSpace X] {f g : X → Y} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) : IsClosed {x | f x = g x} :=
  ⟨(hf.prodMk hg) {z | z.1 ≠ z.2}⟩

def affinePermsOverCocycle {I M A : Type} [Group I] [CommGroup M] [CommGroup A] [MulDistribMulAction I A] (ρ : I → M → M) (r1 : ∀ m, ρ 1 m = m) (r2 : ∀ x y m, ρ (x * y) m = ρ x (ρ y m))
    (π : M →* A) (w : I → A) (hw : ∀ x y, w (x * y) = w x * x • w y) : Subgroup (Equiv.Perm M × I) where
  carrier := {e | (∀ m m', e.1 (m * m') = e.1 m * ρ e.2 m') ∧ ∀ m, π (e.1 m) = w e.2 * e.2 • π m}
  one_mem' := by
    have : w 1 = 1 := by simpa using hw 1 1
    exact ⟨fun m m' => by simp [r1], fun m => by simp [this]⟩
  mul_mem' := by
    rintro ⟨s, x⟩ ⟨t, y⟩ ⟨a, b⟩ ⟨c, d⟩
    refine ⟨fun m m' => ?_, fun m => ?_⟩
    · simp only [Prod.mk_mul_mk, Equiv.Perm.mul_apply] at *
      rw [c, a, r2]
    · simp only [Prod.mk_mul_mk, Equiv.Perm.mul_apply] at *
      rw [b, d, hw, smul_mul', mul_smul, mul_assoc]
  inv_mem' := by
    rintro ⟨s, x⟩ ⟨a, b⟩
    have w1 : w 1 = 1 := by simpa using hw 1 1
    refine ⟨fun m m' => ?_, fun m => ?_⟩
    · apply s.injective
      simp only [Prod.inv_mk] at *
      rw [a, ← r2]; simp [r1]
    · simp only [Prod.inv_mk] at *
      have h := b (s⁻¹ m)
      have h2 := hw x⁻¹ x
      rw [inv_mul_cancel, w1] at h2
      rw [show s (s⁻¹ m) = m by simp] at h
      rw [h, smul_mul', inv_smul_smul, ← mul_assoc, ← h2, one_mul]

theorem c2_lift (hCD : ComplementOverOpenSubgroup) (p : ℕ) [Fact p.Prime] {I M A : Type} [Group I] [TopologicalSpace I] [Pf I] [CommGroup M] [Finite M] [CommGroup A] [MulDistribMulAction I A]
    (q : I →* G0 p) (G : Subgroup (G0 p)) (hq : Continuous q) (qi : Function.Injective q) (hG : IsOpen (G : Set (G0 p))) (qr : q.range = G ⊓ PadicInertiaSubgroup₂ p)
    (ρ : I → M → M) (r1 : ∀ m, ρ 1 m = m) (r2 : ∀ x y m, ρ (x * y) m = ρ x (ρ y m)) (r3 : ∀ x m m', ρ x (m * m') = ρ x m * ρ x m') (r4 : ∀ m, IsLocallyConstant fun x => ρ x m)
    (n : ℕ) (hn : ∀ m : M, m ^ p ^ n = 1) (π : M →* A) (πs : Function.Surjective π) (πe : ∀ x m, π (ρ x m) = x • π m)
    (w : I → A) (hw : ∀ x y, w (x * y) = w x * x • w y) (wl : IsLocallyConstant w) :
    ∃ β : I → M, IsLocallyConstant β ∧ (∀ x y, β (x * y) = β x * ρ x (β y)) ∧ ∀ x, π (β x) = w x := by
  let : TopologicalSpace (Equiv.Perm M) := ⊥
  have : DiscreteTopology (Equiv.Perm M) := ⟨rfl⟩
  have : IsTopologicalGroup (Equiv.Perm M) := { continuous_mul := continuous_of_discreteTopology, continuous_inv := continuous_of_discreteTopology }
  set E := affinePermsOverCocycle ρ r1 r2 π w hw with hE
  have ev : ∀ m : M, IsLocallyConstant fun e : Equiv.Perm M × I => e.1 m := fun m =>
    (IsLocallyConstant.of_discrete fun s : Equiv.Perm M => s m).comp_continuous continuous_fst
  have cE : IsClosed (E : Set (Equiv.Perm M × I)) := by
    change IsClosed {e : Equiv.Perm M × I | (∀ m m', e.1 (m * m') = e.1 m * ρ e.2 m') ∧ ∀ m, π (e.1 m) = w e.2 * e.2 • π m}
    simp only [Set.ofPred_and, Set.ofPred_forall, ← πe]
    refine IsClosed.inter (isClosed_iInter fun m => isClosed_iInter fun m' => c2_eq (ev _) ((ev _).mul ((r4 m').comp_continuous continuous_snd)))
      (isClosed_iInter fun m => c2_eq ((ev m).comp π) ((wl.comp_continuous continuous_snd).mul (((r4 m).comp π).comp_continuous continuous_snd)))
  have : CompactSpace E := isCompact_iff_compactSpace.1 cE.isCompact
  let r : E →* I := (MonoidHom.snd _ _).comp E.subtype
  have rc : Continuous r := continuous_snd.comp continuous_subtype_val
  have rs : Function.Surjective r := fun x => by
    obtain ⟨b, hb⟩ := πs (w x)
    let s : Equiv.Perm M := (⟨ρ x, ρ x⁻¹, fun m => by rw [← r2]; simp [r1], fun m => by rw [← r2]; simp [r1]⟩ : Equiv.Perm M).trans (Equiv.mulLeft b)
    have hs : ∀ m, s m = b * ρ x m := fun m => rfl
    exact ⟨⟨(s, x), fun m m' => by simp only [hs, r3, mul_assoc], fun m => by simp only [hs, map_mul, hb, πe]⟩, rfl⟩
  have hk : ∀ e : E, e ∈ (q.comp r).ker ↔ r e = 1 := fun e => by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, map_eq_one_iff q qi]
  have tr : ∀ e : E, ∀ m, e.1.1 m = e.1.1 1 * ρ (r e) m := fun e m => by have := e.2.1 1 m; rwa [one_mul] at this
  have ex : ∀ e e' : E, e.1.1 1 = e'.1.1 1 → r e = r e' → e = e' := fun e e' a b =>
    Subtype.ext (Prod.ext (Equiv.ext fun m => by rw [tr e, tr e', a, b]) b)
  have ml : ∀ e e' : E, (e * e').1.1 1 = e.1.1 1 * ρ (r e) (e'.1.1 1) := fun e e' => tr e _
  have fa : IsFiniteAbelianNormalPGroup p (q.comp r).ker := by
    refine ⟨?_, ?_, inferInstance, ?_⟩
    · exact Finite.of_injective (fun e : (q.comp r).ker => e.1.1.1 1) fun e e' h => Subtype.ext (ex _ _ h (by rw [(hk _).1 e.2, (hk _).1 e'.2]))
    · intro e
      have h1 := (hk _).1 e.2
      have : ∀ k : ℕ, (e.1 ^ k).1.1 1 = e.1.1.1 1 ^ k := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ', ml, ih, h1, r1, pow_succ']
      refine ⟨n, Subtype.ext (ex _ _ ?_ ?_)⟩
      · rw [SubgroupClass.coe_pow, this, hn]; rfl
      · rw [SubgroupClass.coe_pow, map_pow, h1]; simp
    · intro a ha b hb
      have h1 := (hk _).1 ha
      have h2 := (hk _).1 hb
      exact ex _ _ (by rw [ml, ml, h1, h2, r1, r1, mul_comm]) (by simp [h1, h2])
  obtain ⟨S, cS, S1, S2⟩ := hCD p E (q.comp r) G (hq.comp rc) fa hG
    (by rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 rs, ← MonoidHom.range_eq_map, qr])
  have uq : ∀ a ∈ S, ∀ b ∈ S, r a = r b → a = b := fun a ha b hb h => by
    have : a⁻¹ * b ∈ S ⊓ (q.comp r).ker := ⟨S.mul_mem (S.inv_mem ha) hb, (hk _).2 (by simp [h])⟩
    rw [S1, mem_bot] at this
    exact inv_mul_eq_one.1 this
  have sj : ∀ x, ∃ a ∈ S, r a = x := fun x => by
    obtain ⟨e, rfl⟩ := rs x
    have : e ∈ ((S ⊔ (q.comp r).ker : Subgroup E) : Set E) := by rw [S2]; trivial
    rw [mul_normal] at this
    obtain ⟨a, ha, b, hb, rfl⟩ := this
    exact ⟨a, ha, by simp [(hk _).1 hb]⟩
  choose f fS fr using sj
  refine ⟨fun x => (f x).1.1 1, fun s => ?_, fun x y => ?_, fun x => ?_⟩
  · rw [← isClosed_compl_iff]
    have c1 : IsClosed ((S : Set E) ∩ {e | e.1.1 1 ∉ s}) :=
      cS.inter (((ev 1).comp_continuous (continuous_subtype_val (p := fun e => e ∈ E))) s).isClosed_compl
    convert (c1.isCompact.image rc).isClosed
    ext x
    refine ⟨fun h => ⟨f x, ⟨fS x, h⟩, fr x⟩, ?_⟩
    rintro ⟨e, ⟨a, b⟩, rfl⟩
    have : f (r e) = e := uq _ (fS _) _ a (fr _)
    simpa [this] using b
  · have : f (x * y) = f x * f y := uq _ (fS _) _ (S.mul_mem (fS _) (fS _)) (by simp [fr])
    simp only [this, ml, fr]
  · have := (f x).2.2 1
    rw [π.map_one, smul_one, mul_one] at this
    exact this.trans (congrArg w (fr x))

theorem c2_co {E A : Type} [Group E] [TopologicalSpace E] [CommGroup A] [MulDistribMulAction E A] (I J : Subgroup E) (hJ : J ≤ I) [Fintype (I ⧸ J.subgroupOf I)]
    (β : I → (I ⧸ J.subgroupOf I) → A) (bl : IsLocallyConstant β) (hb : ∀ x y c, β (x * y) c = β x c * x.1 • β y (x⁻¹ • c)) :
    ∃ (u : E → A) (a : A), IsCocycleOn J u ∧ ∀ x : I, ∏ c, β x c = co I J u x * (x.1 • a / a) := by
  classical
  let o : I ⧸ J.subgroupOf I := ((1 : I) : I ⧸ J.subgroupOf I)
  let u : E → A := fun g => if h : g ∈ I then β ⟨g, h⟩ o else 1
  have hu : ∀ x : I, u x = β x o := fun x => dif_pos x.2
  have sm : ∀ x y : I, x • (y : I ⧸ J.subgroupOf I) = ((x * y : I) : I ⧸ J.subgroupOf I) := fun _ _ => rfl
  have so : ∀ c : I ⧸ J.subgroupOf I, c.out • o = c := fun c => by rw [sm, mul_one, QuotientGroup.out_eq']
  have b1 : ∀ c, β 1 c = 1 := fun c => by simpa using hb 1 1 c
  refine ⟨u, (∏ c : I ⧸ J.subgroupOf I, β c.out c)⁻¹, ⟨?_, fun x hx y hy => ?_⟩, fun g => ?_⟩
  · have : (fun x : J => u x) = (fun b => b o) ∘ β ∘ inclusion hJ := funext fun x => hu (inclusion hJ x)
    rw [this]
    exact (bl.comp_continuous (continuous_inclusion hJ)).comp _
  · have h := hb ⟨x, hJ hx⟩ ⟨y, hJ hy⟩ o
    have : (⟨x, hJ hx⟩ : I)⁻¹ • o = o := by
      rw [sm, QuotientGroup.eq]; simpa [mem_subgroupOf] using hx
    rw [this, ← hu, ← hu, ← hu] at h
    exact h
  · have key : ∀ c : I ⧸ J.subgroupOf I, (∏ᶠ (d : I ⧸ J.subgroupOf I) (_ : (c.out : E)⁻¹ * g * d.out ∈ J), (c.out : E) • u ((c.out : E)⁻¹ * g * d.out))
        = β g c * g.1 • β (g⁻¹ • c).out (g⁻¹ • c) / β c.out c := fun c => by
      have cd : ∀ d : I ⧸ J.subgroupOf I, (c.out : E)⁻¹ * g * d.out ∈ J ↔ d = g⁻¹ • c := fun d => by
        rw [eq_inv_smul_iff, eq_comm]
        conv_rhs => rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' d, sm, QuotientGroup.eq, mem_subgroupOf]
        simp [mul_assoc]
      rw [finprod_eq_single _ (g⁻¹ • c) fun d hd => by simp [cd, hd], finprod_eq_if, if_pos ((cd _).2 rfl)]
      have h1 := hu (c.out⁻¹ * (g * (g⁻¹ • c).out))
      have h2 := hb c.out c.out⁻¹ c
      rw [mul_inv_cancel, b1, show c.out⁻¹ • c = o by rw [inv_smul_eq_iff, so]] at h2
      rw [hb, hb, inv_inv, so] at h1
      rw [mul_assoc]
      erw [h1]
      rw [smul_mul', eq_div_iff_mul_eq', mul_right_comm, mul_comm _ (β c.out c), ← h2, one_mul]
      exact smul_inv_smul _ _
    unfold co
    simp only [key]
    rw [finprod_eq_prod_of_fintype, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Finset.smul_prod',
      Fintype.prod_equiv (MulAction.toPerm g⁻¹) (fun c => β (g⁻¹ • c).out (g⁻¹ • c)) (fun c => β c.out c) fun _ => rfl, smul_inv']
    generalize (∏ c : I ⧸ J.subgroupOf I, β c.out c) = a
    rw [inv_div_inv, div_mul_div_cancel, mul_div_cancel_right]

theorem c2_of : L1 → C1 → ComplementOverOpenSubgroup → C2 := by
  intro h1 _ hCD p _ G hG A _ _ _ n U hn Un Uo hU w hw
  classical
  obtain ⟨In1, In2⟩ := (h1 p).2.2.2.2 (PadicInertiaSubgroup₂ p) (by simp)
  set I := (PadicInertiaSubgroup₂ p).subgroupOf G with hI
  have : CompactSpace G := isCompact_iff_compactSpace.1 (G.isClosed_of_isOpen hG).isCompact
  have cI : IsClosed (I : Set G) := In2.preimage continuous_subtype_val
  have : CompactSpace I := isCompact_iff_compactSpace.1 cI.isCompact
  have mJ : ∀ x : I, x ∈ (I ⊓ U).subgroupOf I ↔ x.1 ∈ U := fun x => by simp [mem_subgroupOf]
  have oJ : IsOpen (((I ⊓ U).subgroupOf I : Subgroup I) : Set I) := by
    convert Uo.preimage (continuous_subtype_val (p := fun x => x ∈ I)); ext x; exact mJ x
  have := quotient_finite_of_isOpen _ oJ
  have := Fintype.ofFinite (I ⧸ (I ⊓ U).subgroupOf I)
  have lc : ∀ m : I ⧸ (I ⊓ U).subgroupOf I → A, IsLocallyConstant fun (x : I) (c : I ⧸ (I ⊓ U).subgroupOf I) => x.1 • m (x⁻¹ • c) := fun m => by
    refine (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(x⁻¹ * ·) ⁻¹' _, oJ.preimage (continuous_const.mul continuous_id), by simp, fun y hy => funext fun c => ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, y = x * j := ⟨x⁻¹ * y, by simp⟩
    have hj : j.1 ∈ U := (mJ j).1 (by simpa using hy)
    have : ∀ d : I ⧸ (I ⊓ U).subgroupOf I, j⁻¹ • d = d := fun d => by
      induction d using QuotientGroup.induction_on with
      | H d =>
        change ((j⁻¹ * d : I) : I ⧸ (I ⊓ U).subgroupOf I) = d
        rw [QuotientGroup.eq, mJ]
        simpa using Un.conj_mem' _ hj d.1
    simp only [mul_inv_rev, mul_smul, this, Subgroup.coe_mul, (hU _ hj).2]
  have pe : ∀ (x : I) (m : I ⧸ (I ⊓ U).subgroupOf I → A), ∏ c, x.1 • m (x⁻¹ • c) = x.1 • ∏ c, m c := fun x m => by
    rw [← Finset.smul_prod', Fintype.prod_equiv (MulAction.toPerm x⁻¹) (fun c => m (x⁻¹ • c)) m fun _ => rfl]
  obtain ⟨β, b1, b2, b3⟩ := c2_lift hCD p (M := I ⧸ (I ⊓ U).subgroupOf I → A) (A := A) (G.subtype.comp I.subtype) G (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective) hG (by rw [MonoidHom.range_comp, range_subtype, hI, subgroupOf_map_subtype, inf_comm])
    (fun x m c => x.1 • m (x⁻¹ • c)) (fun m => by simp) (fun x y m => by simp [mul_smul]) (fun x m m' => funext fun c => smul_mul' _ _ _) lc n (fun m => funext fun c => hn _)
    ⟨⟨fun m => ∏ c, m c, by simp⟩, fun a b => Finset.prod_mul_distrib⟩ (fun a => ⟨Pi.mulSingle ((1 : I) : I ⧸ (I ⊓ U).subgroupOf I) a, by simp⟩) pe
    (fun x => w x) (fun x y => hw.2 _ x.2 _ y.2) hw.1
  obtain ⟨u, a, z, h⟩ := c2_co I (I ⊓ U) inf_le_left β b1 fun x y c => congrFun (b2 x y) c
  exact ⟨u, a, z, fun x hx => (b3 ⟨x, hx⟩).symm.trans (h ⟨x, hx⟩)⟩
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
