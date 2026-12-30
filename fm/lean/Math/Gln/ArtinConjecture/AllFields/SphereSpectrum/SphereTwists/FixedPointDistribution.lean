import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.VectorGroupSphere
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open Topology
variable {p n : ℕ} [Fact p.Prime] {Γ G V A B Δ X Y : Type} [Group Γ] [Group G] [AddCommGroup A] [Module (ZMod p) A] [AddCommGroup B] [Module (ZMod p) B]
  [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] {Φ : Sys (ZMod p) Γ V A}

theorem Tr.transfer (odd : p ≠ 2) {N M : Subgroup Γ} {c η : List V → A → B} (h : Tr (Φ.res N.subtype) n c) (v : Φ.Valid) (le : N ≤ M) (σ : M)
    (cov : ∀ γ ∈ M, γ ∈ N ∧ σ * γ * σ.1⁻¹ ∈ N ∨ γ * σ.1⁻¹ ∈ N ∧ σ * γ ∈ N) (co : (Φ.res M.subtype).IsCo η)
    (e : ∀ s, ∀ a ∈ Φ.sub s, cut n c s a + cut n c (s.map (Φ.act σ)) (Φ.ρ σ a) = η s a) (x) (cl : d x = 0) (z : (Φ.res M.subtype).desc η x = 0) : ∃ y, d y = x := by
  let S := Φ.res N.subtype
  let T := Φ.res M.subtype
  have vS : S.Valid := v.res _ Subtype.val_injective
  have vT : T.Valid := v.res _ Subtype.val_injective
  let o (γ) (s : List V) (a) := S.of (s.map (Φ.act γ)) (Φ.ρ γ a)
  have o1 (γ δ) (s : List V) (a) : o γ (s.map (Φ.act δ)) (Φ.ρ δ a) = o (γ * δ) s a := congrArg₂ S.of (by simp [v.act_mul]) (v.ρ_mul _ _ _).symm
  have o2 {s a} (m : a ∈ Φ.sub s) (γ δ) (k : γ * δ⁻¹ ∈ N) : o γ s a = o δ s a := by
    rw [← inv_mul_cancel_right γ δ, ← o1]; exact vS.of_act ⟨_, k⟩ (v.sub_act δ s a m)
  have ic : T.IsCo fun s a => o 1 s a + o σ s a := by
    refine ⟨by simp [o], fun s => linOn_of_add fun a x b y => ?_, fun s a _ z => ?_, fun γ s a m _ => (congrArg₂ _ (o1 1 γ s a) (o1 σ γ s a)).trans ?_⟩
    · have this (γ) : o γ s (a + b) = o γ s a + o γ s b := (congrArg _ ((v.lin γ).1 a b)).trans ((S.isCo_of.lin _).add _ (v.sub_act γ s a x) _ (v.sub_act γ s b y))
      rw [this, this]; abel
    · have this (γ) : o γ s a = 0 := Sys.of_null (v.null_act γ s a z)
      simp [this]
    · obtain ⟨x, y⟩ | ⟨x, y⟩ := cov γ γ.2
      · rw [o2 m _ _ y, o2 m _ 1 (by simpa)]
      · rw [one_mul, o2 m _ _ x, add_comm, o2 m _ 1 (by simpa)]
  have mp : S.IsMap T (Subgroup.inclusion le) id id := ⟨fun _ _ => rfl, fun _ _ => linOn_of_add (by simp), by intros; rfl, by simp [S, T], by simp [S, T]⟩
  obtain ⟨t, ht⟩ : ∃ t : T.Ch →ₗ[ZMod p] S.Ch, ∀ x, d (t x) = t (d x) ∧ S.desc (cut n c) (t x) = T.desc η x ∧ S.map T id id (t x) = (2 : ZMod p) • x := by
    refine ⟨T.desc fun s a => o 1 s a + o σ s a, Sys.Ch.ind (fun s a m => ?_) (by simp +contextual)⟩
    have this (γ : M) : d (o γ s a) = cob (o γ · a) s ∧ S.desc (cut n c) (o γ s a) = cut n c (s.map (Φ.act γ)) (Φ.ρ γ a) ∧ S.map T id id (o γ s a) = T.of s a :=
      have k := v.sub_act γ s a m
      ⟨(vS.d_of k).trans (by rw [ArtinSoluble.Z.K.cob_map]), h.desc_of k, (mp.map_of k).trans (by rw [List.map_id]; exact vT.of_act γ m)⟩
    have one := this 1
    rw [M.coe_one, v.list_one, v.ρ_one] at one
    rw [ic.desc_of m, ic.desc_d vT m, co.desc_of m]
    simp only [map_add, one, this, ArtinSoluble.Z.K.cob_add, e s a m, two_smul, and_self]
  obtain ⟨y, e⟩ := h.inj (t x) (by rw [(ht x).1, cl, map_zero]) ((ht x).2.1.trans z)
  exact ⟨(2⁻¹ : ZMod p) • S.map T id id y, by
    rw [Sys.d_smul, (mp.isHom vS vT).comm, e, (ht x).2.2, inv_smul_smul₀ (Ring.two_ne_zero (by rwa [ZMod.ringChar_zmod_n]))]⟩

theorem const_valid (v : Φ.Valid) {S Z : Submodule (ZMod p) A} (s : ∀ γ, ∀ a ∈ S, Φ.ρ γ a ∈ S) (z : ∀ γ, ∀ a ∈ Z, Φ.ρ γ a ∈ Z) : (Φ.const S Z).Valid :=
  ⟨v.1, v.2, v.3, v.4, v.5, v.6, by simp, by simp, fun γ _ => s γ, fun γ _ => z γ⟩

theorem const_isMap (Φ : Sys (ZMod p) Γ V A) {S Z S' Z'} (s : S ≤ S') (z : Z ≤ Z') : (Φ.const S Z).IsMap (Φ.const S' Z') id id id :=
  ⟨fun _ _ => rfl, fun _ _ => linOn_of_add (by simp), by intros; rfl, fun _ _ => s, fun _ _ _ _ m => z m⟩

theorem quasiIso_quotient_of_acyclic (v : Φ.Valid) {Z : Submodule (ZMod p) A} (st : ∀ γ, ∀ a ∈ Z, Φ.ρ γ a ∈ Z) (ac : ∀ x : (Φ.const Z ⊥).Ch, d x = 0 → ∃ y, d y = x) :
    IsQuasiIsomorphism ((Φ.const ⊤ ⊥).map (Φ.const ⊤ Z) id id) := by
  obtain ⟨P, P1, P2, P3⟩ : ∃ P : List V → A →ₗ[ZMod p] A, (∀ s a, P s a ∈ Z) ∧ (∀ s, ∀ a ∈ Z, P s a = a) ∧
      ∀ γ x s a, P ((x :: s).map (Φ.act γ)) (Φ.ρ γ a) = Φ.ρ γ (P (x :: s) a) := by
    obtain ⟨fr, hfr⟩ := v.exists_coord
    obtain ⟨π, e⟩ := exists_comp Z.subtype .id (by simp)
    replace e (a) (m : a ∈ Z) : (π a).1 = a := congrArg Subtype.val (e ⟨a, m⟩)
    exact ⟨fun s => (v.lin ((s.map fr).headD 1)).mk' ∘ₗ Z.subtype ∘ₗ π ∘ₗ (v.lin ((s.map fr).headD 1)⁻¹).mk', fun _ _ => st _ _ (π _).2,
      fun s a m => by simp [e _ (st _ a m), ← v.ρ_mul, v.ρ_one], by simp [hfr, ← v.ρ_mul]⟩
  have ex {S Z S'} (P : List V → A →ₗ[ZMod p] A) (m : ∀ s a, P s a ∈ (S' : Submodule (ZMod p) A)) (z : ∀ s, ∀ a ∈ (Z : Submodule (ZMod p) A), P s a = 0)
      (e : ∀ γ x s a, P ((x :: s).map (Φ.act γ)) (Φ.ρ γ a) = Φ.ρ γ (P (x :: s) a)) :
      ∃ t : _ →ₗ[ZMod p] _, ∀ s, ∀ a ∈ S, t ((Φ.const S Z).of s a) = (Φ.const S' ⊥).of s (P s a) := by
    refine ⟨Sys.desc _ fun s a => Sys.of _ s (P s a), fun s a => Sys.IsCo.desc_of <|
      show (Φ.const S Z).IsCo fun s a => (Φ.const S' ⊥).of s (P s a) from ⟨fun _ => Sys.of_nil, fun s => linOn_of_add fun a _ b _ => ?_,
      fun s a _ k => Sys.of_null (z s a k), ?_⟩⟩
    · rw [map_add]; exact ((Φ.const S' ⊥).isCo_of.lin s).add _ (m _ _) _ (m _ _)
    · rintro γ (_ | ⟨x, s⟩) a - -
      exacts [by simp, (congrArg _ (e γ x s a)).trans ((Φ.const S' ⊥).isCo_of.4 γ _ _ (m _ _) (show Φ.ρ γ _ ∈ S' by rw [← e]; exact m _ _))]
  obtain ⟨t, ht⟩ := @ex ⊤ ⊥ Z P P1 (by simp) P3
  obtain ⟨u, hu⟩ := @ex ⊤ Z ⊤ (1 - P ·) (by simp) (by simp +contextual [P2]) fun γ x s a => (congrArg (Φ.ρ γ a - ·) (P3 γ x s a)).trans ((v.lin γ).map_sub _ _).symm
  have sb (γ a) (m : a ∈ (⊥ : Submodule (ZMod p) A)) : Φ.ρ γ a ∈ (⊥ : Submodule (ZMod p) A) := (congrArg _ m).trans (v.lin γ).map_zero
  have a := const_isMap Φ (S := Z) le_top (le_refl ⊥)
  have b := const_isMap Φ (Z' := Z) (le_refl ⊤) bot_le
  have di := (a.isHom (const_valid v st sb) (const_valid v (by simp) sb)).comm
  have dm := (b.isHom (const_valid v (by simp) sb) (const_valid v (by simp) st)).comm
  have hi (s x) (m : x ∈ Z) := a.map_of (s := s) m
  have hm (s x) := b.map_of (s := s) (a := x) trivial
  generalize (Φ.const Z ⊥).map (Φ.const ⊤ ⊥) id id = i, (Φ.const ⊤ ⊥).map (Φ.const ⊤ Z) id id = m at *
  have sum (Z s a) : (Φ.const ⊤ Z).of s (P s a) + Sys.of _ s (a - P s a) = Sys.of _ s a := by
    rw [← ((Φ.const ⊤ Z).isCo_of.lin s).add _ trivial _ trivial]; simp
  have nu (s a) (k : a ∈ Z) : (Φ.const ⊤ Z).of s a = 0 := Sys.of_null k
  have e1 : ∀ x, t (i x) = x ∧ m (i x) = 0 := Sys.Ch.ind (by simp +contextual [hi, hm, ht, P2, nu]) (by simp +contextual)
  have e2 : ∀ x, m (u x) = x := Sys.Ch.ind (fun s a _ => by simpa [hu, hm, nu, P1] using sum Z s a) (by simp +contextual)
  have e3 := LinearMap.congr_fun (Sys.hom_ext (f := i ∘ₗ t + u ∘ₗ m) (g := .id) (by simp [hi, hm, ht, hu, P1, sum]))
  have key (x) (cl : d x = 0) (z : m x = 0) : ∃ y, d (i y) = x := by
    obtain ⟨x, rfl⟩ : ∃ y, i y = x := ⟨t x, by simpa [z] using e3 x⟩
    exact (ac x (by rw [← (e1 (d x)).1, ← di, cl, map_zero])).imp fun y e => by rw [di, e]
  have dd := (const_valid (S := ⊤) v (by simp) sb).isDifferentialGraded₂.dd
  refine ⟨fun x y cl e => ?_, fun y cl => ?_⟩
  · obtain ⟨z, k⟩ := key (x - d (u y)) (by simp [cl, dd]) (by simp [← dm, e2, e])
    exact ⟨i z + u y, by simp [k]⟩
  · obtain ⟨z, k⟩ := key (d (u y)) (dd _) (by rwa [← dm, e2])
    exact ⟨u y - i z, 0, by simp [k], by simp [e1, e2]⟩

theorem exists_restrict {j : Y → X} (o : IsOpenEmbedding j) : ∃ E : Sc p X → Sc p Y, Set.BijOn E {a | ∀ x ∉ Set.range j, a.1 x = 0} .univ ∧
    ∀ a : Sc p X, (∀ x ∉ Set.range j, a.1 x = 0) → ∀ y, (E a).1 y = a.1 (j y) := by
  have this (a : Sc p X) (m : ∀ x ∉ Set.range j, a.1 x = 0) : ∃ b : Sc p Y, ∀ y, b.1 y = a.1 (j y) :=
    ⟨⟨_, a.2.1.comp_continuous o.continuous, .intro (o.isInducing.isCompact_preimage' a.2.2
      ((a.2.1.isOpen_fiber 0).isClosed_compl.closure_subset.trans (support_subset_iff'.2 m))) fun _ => image_eq_zero_of_notMem_tsupport (f := a.1)⟩, fun _ => rfl⟩
  choose! E e using this
  refine ⟨E, ⟨fun _ _ => trivial, fun a x b y k => Subtype.ext (funext fun z => ?_), fun b _ => ?_⟩, e⟩
  · obtain ⟨z, rfl⟩ | n := em (z ∈ Set.range j)
    exacts [by rw [← e a x, k, e b y], by rw [x z n, y z n]]
  · have ex := o.injective.extend_apply b.1 0
    have c := IsCompact.image b.2.2 o.continuous
    have z : ∀ x ∉ j '' tsupport b.1, extend j b.1 0 x = 0 := support_subset_iff'.1 (support_extend_zero_subset.trans (Set.image_mono (subset_tsupport _)))
    have m : extend j b.1 0 ∈ schwartzFunctions₃ _ _ := ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      obtain ⟨y, -, rfl⟩ | n := em (x ∈ j '' tsupport b.1)
      · simpa [← o.map_nhds_eq, ex] using b.2.1.eventually_eq y
      · filter_upwards [c.isClosed.compl_mem_nhds n] with y k; rw [z x n, z y k], .intro c z⟩
    exact ⟨⟨_, m⟩, extend_apply' b.1 (0 : X → _), Subtype.ext (funext fun y => (e ⟨_, m⟩ (extend_apply' b.1 (0 : X → _)) y).trans (ex y))⟩

variable [StableData p] [Stable p] {Q H : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {r : Representation ℤ H Q} (D : Frame p r)
  {Q₀ H₀ : Type} [AddCommGroup Q₀] [TopologicalSpace Q₀] [IsTopologicalAddGroup Q₀] [T2Space Q₀] [Group H₀] [TopologicalSpace H₀]
  [IsTopologicalGroup H₀] {r₀ : Representation ℤ H₀ Q₀} (D₀ : Frame p r₀) [Subsingleton Q₀]

theorem twist_origin [AddCommGroup Δ] [Module ℚ Δ] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] {k : Type} [Field k] [Algebra (ZMod p) k] [Mean p k]
    (odd : p ≠ 2) (g0 : D₀.g = 0) (g1 : Odd D.g) {ρ : Representation ℤ (G × ℤˣ) Δ} (hρ : ∀ u a, ρ (1, u) a = u • a) (ε : ℤˣ →* H) (hε : ∀ u x, r (ε u) x = u • x)
    (α : HomeomorphismAction (Aff ρ) X) {j : Y × Q → X} (o : IsOpenEmbedding j) (ℓ : Δ →+ C(Y, Q)) (de : ∀ y, DenseRange (ℓ · y))
    (hj : ∀ a u y x, α.f ⟨a, 1, u⟩ (j (y, x)) = j (y, ℓ a y + u • x)) (fix : ∀ x ∉ Set.range j, (∀ γ, α.f γ x ∉ Set.range j) ∧ ∀ g, α.f ⟨0, g, 1⟩ x = x)
    {ω : Aff ρ →* k} (hω : ∃ g, ω ⟨0, 1, -1⟩ = ω ⟨0, g, 1⟩) {T : Pic p (Aff ρ)} {φ : Sc p X →ₗ[ZMod p] k} (ne : φ ≠ 0) (sp : Sp₀ (α.rep p) (line p ω) T φ) :
    Pic.comap ((Aff.inr ρ).comp (.inl _ _)) T = 1 := by
  set q : Aff ρ →* G := .comp (.fst _ _) (Aff.lin ρ)
  set w : G →* Aff ρ := (Aff.inr ρ).comp (.inl _ _)
  have su : Surjective q := fun g => ⟨w g, rfl⟩
  have le : (Aff.lin ρ).ker ≤ q.ker := fun _ m => congrArg Prod.fst m
  let σ : q.ker := ⟨⟨0, 1, -1⟩, rfl⟩
  have cov (γ : Aff ρ) (m : γ.g.1 = 1) : let N := (Aff.lin ρ).ker; γ ∈ N ∧ σ * γ * σ.1⁻¹ ∈ N ∨ γ * σ.1⁻¹ ∈ N ∧ σ * γ ∈ N := by
    rcases Int.units_eq_one_or γ.g.2 with e | e <;> simp [σ, Prod.ext_iff, m, e]
  obtain ⟨L, rfl⟩ : ∃ L, T = Pic.comap q L := by
    let Φ := bar (line p (1 : Aff ρ →* ZMod p))
    have v (N : Subgroup _) : (Φ.res N.subtype).Valid := (bar_valid _).res _ Subtype.val_injective
    have this (Z : Type) [TopologicalSpace Z] [Subsingleton Z] [Zero Z] : Nonempty (Sc p Z ≃ₗ[ZMod p] ZMod p) := ⟨.ofBijective (.proj 0 ∘ₗ Submodule.subtype _)
      ⟨fun _ _ e => Subtype.ext (funext fun z => Subsingleton.elim 0 z ▸ e), fun a => ⟨⟨fun _ => a, .const _, .of_compactSpace _⟩, rfl⟩⟩⟩
    obtain ⟨⟨E⟩, ⟨F⟩⟩ := this (Unit × Q₀), this Unit
    obtain ⟨c, t⟩ : ∃ c : ℕ → ZMod p → ZMod p, Tr (Φ.res (Aff.lin ρ).ker.subtype) D₀.g fun s => c s.length :=
      ⟨fun n a => F (D₀.ptr (.replicate n 1) (E.symm a)), (D₀.isTrace (v _) (Aff.isVec bijective_of_rat) E.symm (by simp) (fun _ => E.symm.bijective.bijOn_univ)
        (fun _ => rfl) 0 (fun _ => (surjective_to_subsingleton _).denseRange) (by simp [Φ]) (fun _ => 1) fun _ _ _ => (one_mul _).symm).equiv
        F.toLinearMap F.bijective (by simp)⟩
    rw [g0] at t
    have co : Coc Φ 1 0 fun _ a => a := ⟨bar_valid _, by simp, fun _ _ _ _ z => z, by simp [Φ], fun | [_, _], _, _, _ => by simp [ArtinSoluble.Z.K.cob_cons]⟩
    have ic := co.isCo q.ker.subtype (by simp)
    have ic' := (co.map (τ := 1) (.mulRight _ (2 * c 1 1)) (by simp)).isCo q.ker.subtype (by simp)
    have tr : Tr (Φ.res q.ker.subtype) 0 fun _ a => a := by
      refine ⟨ic, fun _ l _ _ => if_neg l, by simp, co.cut_closed, fun x cl z => t.transfer odd co.1 le σ cov ic' (fun s a _ => ?_) x cl ?_,
        fun a _ => ⟨Sys.of _ [1] a, ((v _).d_of trivial).trans (by simp [ArtinSoluble.Z.K.cob_cons]), ic.desc_of trivial⟩⟩
      · have : c 1 a = a * c 1 1 := by simpa [cut] using (t.lin [1]).smul a 1 trivial
        by_cases l : s.length = 1 <;> simp [Φ, cut, l, this]; ring
      · refine (LinearMap.congr_fun (Sys.hom_ext (g := (Sys.desc _ (cut 0 fun _ a => a)).smulRight (2 * c 1 1)) fun s _ a m => ?_) x).trans (mul_eq_zero_of_left z _)
        rw [LinearMap.smulRight_apply, ic.desc_of m, ic'.desc_of m]; simp [cut, mul_assoc]
    obtain ⟨χ, L, b, b1, b2, b3⟩ := (ext_ker su).exists_spherical (ActsByMeans.line 1).bar tr T⁻¹
    refine ⟨L, inv_mul_eq_one.1 (Sp.eq_one (φ := id) ⟨(ActsByMeans.line 1).bar, .line ((Units.coeHom _).comp (χ.comp q)), b1.congr fun | _, [x], _, a, _ => ?_⟩ one_ne_zero)⟩
    exact (b2.desc_of trivial).symm.trans ((b3 (Sys.of _ [x] a) (((v _).d_of trivial).trans (by simp [ArtinSoluble.Z.K.cob_cons]))).trans (ic.desc_of trivial))
  let Z := (vanish (ZMod p) (ZMod p) (Set.range j)ᶜ).comap (schwartzFunctions₃ _ X).subtype
  have st (γ a) (m : a ∈ Z) : α.rep p γ a ∈ Z := fun x n => m _ ((fix x n).1 γ⁻¹)
  let Φ := (bar (α.rep p)).const Z ⊥
  have v : Φ.Valid := const_valid (bar_valid _) st (by simp)
  obtain ⟨E, bi, hE⟩ := exists_restrict (p := p) o
  have eqv (b u a) (m : a ∈ Z) (y x) : (E (α.rep p ⟨b, 1, u⟩ a)).1 (y, ℓ b y + u • x) = (E a).1 (y, x) := by rw [hE a m, hE (α.rep p _ a) (st ⟨b, 1, u⟩ a m), ← hj, α.rep_f]
  let fr (γ : Aff ρ) : C(Y, Aff r) := ⟨fun y => ⟨ℓ γ.v y, ε γ.g.2⟩, Aff.cont (ℓ γ.v).2 (continuous_const (y := ε γ.g.2))⟩
  have t := D.isTrace (v.res (Aff.lin ρ).ker.subtype Subtype.val_injective) (Aff.isVec bijective_of_rat) E
    (fun _ a x b y => by ext; simp [hE a x, hE b y, hE (a + b) (add_mem x y)]) (fun _ => bi) (fun _ => rfl) (fun γ => ℓ γ.1.v)
    (fun y => (de y).mono (Set.range_subset_iff.2 fun x => by exact ⟨⟨⟨x, 1⟩, rfl⟩, rfl⟩))
    (by rintro ⟨⟨b, g⟩, rfl : g = 1⟩ _ a m y x; rw [← eqv b 1 a m, one_smul]; rfl) fr fun _ _ _ => by ext <;> simp [fr, Φ]
  have z : (Φ.res q.ker.subtype).IsCo fun _ _ => (0 : Sc p Y) := ⟨by simp, fun _ => linOn_of_add (by simp), by simp, by simp⟩
  have ac (x cl) := t.transfer odd v le σ cov z (fun s a m => by
    simp only [cut, List.length_map]; split_ifs; swap; exact add_zero _
    refine Subtype.ext (funext fun y => add_eq_zero_iff_eq_neg'.2 ?_)
    have this (γ) : fr (σ * γ) y = ⟨0, ε (-1)⟩ * fr γ y := by ext <;> simp [fr, σ, hρ, hε, ← map_mul]
    simpa [Φ, comp_def, this, D.neg (ε (-1)) (by simp [hε]), g1.neg_one_pow] using
      D.tr_sym ⟨0, ε (-1)⟩ (s.map (fr · y)) (f := Sc.slice y (E a)) (f' := Sc.slice y (E (α.rep p σ a))) fun x => by simpa [hε] using eqv 0 (-1) a m y x)
    x cl (LinearMap.congr_fun (Sys.hom_ext (g := 0) fun _ _ _ m => z.desc_of m) x)
  have c := Sp.isCocycle_of_spherical sp
  have co : Coc Φ (line p ω) 0 fun _ => φ := ⟨v, fun _ _ _ _ _ _ => φ.map_add _ _, fun s l a _ => c.3 s l a trivial, fun γ s l a _ => c.4 γ s l a trivial,
    fun s l a _ => c.5 s l a trivial⟩
  have ω1 (a) : ω ⟨a, 1⟩ = 1 := by
    let z : Aff ρ := ⟨(2⁻¹ : ℚ) • a, 1⟩
    have : ⟨a, 1⟩ * (σ * z) = z * σ := Aff.ext (by simp [σ, z, hρ]; module) (by simp [z])
    exact ((Group.isUnit (σ * z)).map ω).mul_eq_right.1 (by rw [← map_mul, this]; simp [mul_comm])
  have kill (a) (m : a ∈ Z) : φ a = 0 := by
    have v := v.res (Aff.lin ρ).ker.subtype Subtype.val_injective
    have ic := co.isCo (Aff.lin ρ).ker.subtype (by rintro ⟨⟨b, g⟩, rfl : g = 1⟩; simp [ω1])
    obtain ⟨y, e⟩ := t.inj (Sys.of _ [1] a) ((v.d_of m).trans (by simp [ArtinSoluble.Z.K.cob_cons])) ((t.desc_of m).trans (if_neg (by simp [g1.pos.ne'])))
    rw [← desc_d_eq ic v co.cut_closed y, e, ic.desc_of m]; rfl
  obtain ⟨a, ne : φ a ≠ 0⟩ := DFunLike.ne_iff.1 ne
  have ω2 (g) : ω ⟨0, g, 1⟩ = 1 := (mul_eq_right₀ ne).1 <| (c.nat (w g) [1] rfl a trivial).symm.trans <| sub_eq_zero.1 <| (φ.map_sub _ _).symm.trans <|
    kill _ fun x n => sub_eq_zero.2 (congrArg a.1 (show α.f (w g)⁻¹ x = x by rw [← map_inv]; exact (fix x n).2 _))
  obtain rfl : ω = 1 := MonoidHom.ext fun γ => by
    obtain ⟨g, h⟩ := hω
    rw [show γ = ⟨γ.v, 1⟩ * ⟨0, 1, γ.g.2⟩ * ⟨0, γ.g.1, 1⟩ from Aff.ext (by simp) (by simp)]
    rcases Int.units_eq_one_or γ.g.2 with e | e <;> simp only [map_mul, e, h, ω1, ω2, MonoidHom.one_apply]
  have me : ((bar (α.rep p)).const ⊤ Z).HasMeans p := ⟨const_valid (bar_valid _) (by simp) st, α.mn, fun _ _ =>
    ⟨⟨fun _ _ => trivial⟩, _, _, inferInstance, AddMonoidHom.mk' (fun (a : Sc p X) (x : ↥(Set.range j)ᶜ) => a.1 x) fun _ _ => rfl, fun _ => rfl,
      fun _ _ => ⟨fun e x m => congrFun e ⟨x, m⟩, fun m => funext fun x => m x x.2⟩⟩⟩
  have s := Sp.of_pull (q := q) (r := .id _) (σ := line p 1) (L := L) (c := fun _ => φ) su me (const_isMap _ le_rfl bot_le) .id
    (fun _ => quasiIso_quotient_of_acyclic ((bar_valid (α.rep p)).res q.ker.subtype Subtype.val_injective) (fun γ => st γ) ac) ⟨me.1, c.2, fun _ _ a _ => kill a, c.4, c.5⟩ sp
  have one : ActsByMeans (1 : ModPRepresentation p G (ZMod p)) := fun _ => .id
  have s : Sp₀ 1 (line p 1) (Pic.comap w (Pic.comap q L)) fun c : ZMod p => φ (c • a) :=
    ⟨one.bar, fun g => sp.2 (w g), s.3.pull (E := one.bar.fam) (w := w.toFunctor) (π := w) (f := fun _ _ c => c • a)
      ⟨w.map_mul, by intros; trivial, by rintro _ _ _ _ _ rfl; simp, by simp [add_smul], by simp, fun (g : G) _ _ c _ x n => sub_eq_zero.2
        (congrArg (c • a).1 (show x = α.f (w g)⁻¹ x by rw [← map_inv]; exact ((fix x n).2 _).symm)),
        fun _ _ _ u _ => by rw [sub_eq_zero.2 (IsMean₂.smul.left a u)]; exact zero_mem _⟩⟩
  exact eq_one_of_triv s (by simpa) (by ext; simp)

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
