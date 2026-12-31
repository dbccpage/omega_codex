import Gln.GaussianModel.Ramanujan.Lifting.LiftsFromWeights

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Variety Filter GrMod RamanujanBound.Lift
open scoped PowerSeries LaurentSeries TensorProduct

noncomputable section

variable {k : Type} [Field k] {P : Variety k} [P.Projective] {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] {π : P.Covering Γ}
  {𝒞 : Colours Ω} [𝒞.Invariant Γ] {O : π.Operators 𝒞} {p : ℕ} [Fact p.Prime] [CharP k p] {C : ℕ → LenCat k} (L : ∀ n, O.Start p (C n) (C (n + 1)))
  {B : P.Params} {a : B.τ → k⟦X⟧} {h : P.G} {S S' : Sections k O.deg (eqns O.toAlg B)} {D : LenCat k⸨X⸩} {𝓣 : S.Lifted C D} {𝓣' : S'.Lifted C D}
  {M N : GrMod O.deg (Fam C)}

variable (a h 𝓣) in
structure Assembled (q : (glue fun n => (L n).module) ⟶ M) where
  E : P.Sheaf D
  sat : 𝓣.Sat M E
  K : E.Colouring π 𝒞
  lat : ∀ᶠ g in far h, S.lattice (M.twist g)
  pres : ∀ᶠ g in far h, Presents sat.hom ⊥ g
  nonemptyGlueMapData (T : π.Piece) (J) [P.Homog J] (z) : Nonempty (LiftColouring J a q sat (glueMap fun n => toNear (L n) z)
    (fun A => glueMap fun n => colour (L n) (T.cyclic J z) A) (K.e (T.cyclic J z)))

theorem exists_assembled [P.Integral] (H : Source (glue fun n => (L n).module) B h) (smooth : P.SmoothAlong π.I) (dom : (Average.family B).Horizontal P.generic)
    {Δ box R : Set P.G} (ray : OnRay h Δ) (fin : box.Finite) (hR : R ∈ far h) :
    ∃ c, ∃ G ∈ far h, ∀ (S : Sections k O.deg (eqns O.toAlg B)) (D) (𝓣 : S.Lifted C D), S.Δ = Δ → S.box = box → (∀ g ∈ R, ∃ w, FibreWeight L S g w) →
      ∀ a, IsArc a → ∀ M (q : (glue fun n => (L n).module) ⟶ M), (∀ b, IsQuot (arcIdeal B a) q b) → ∀ ν : π.Piece → ∀ J [P.Homog J], 𝒞 → P.G → ℝ,
      (∀ (T : π.Piece) J [P.Homog J] z, B.ideal ≤ J → NearWeights L h S (T.cyclic J z) (ν T J) ∧ ∀ g, ∃ c, ∀ A, ν T J A g ≤ c * 𝒞.mass A) →
      (∀ g ∈ G, S.lattice (M.twist g)) ∧ ∃ E : Assembled L a h 𝓣 q, IsLift B a h c (fun g => len (E.E.obj g)) E.E ∧
        ∀ (T : π.Piece) J [P.Homog J] z, ∀ᶠ g in far h, ∀ A, E.K.euler (T.cyclic J z) A g = ν T (flatLimit B a J) A g := by
  have hh := H.polarises
  obtain ⟨G, hG, spec⟩ := (Eventually.and hR (ray.far (H.flat_arc.and H.good_quot))).exists_mem
  have up := far_ray (H := (· ∈ G)) hG
  obtain ⟨c, reg, deep⟩ := ((eventually_far.1 (far_ray up) 0).and (eventually_forall_ge_atTop.2 (fin.eventually_all.2 fun δ _ => H.deep_quot δ))).exists
  refine ⟨c, G, hG, ?_⟩
  rintro S D 𝓣 rfl rfl fibre a arc M q hq ν near
  have := (epi_iff q).2 (hq · |>.epi)
  have lin := Lin.of_epi q
  have on := onArc hq le_rfl
  have lat (g) (m : g ∈ G) : S.lattice (M.twist g) := (fibre g (spec g m).1).imp fun w e =>
    .of_thin (fun δ d => ((spec g m).2 δ d).1 a M q arc (hq _)) ((on.torsion arc).twist g) fun n U t =>
      e n ((Tors.forget _).obj U) _ ((mapCoefficientsFunctor _ (Fam.val U)).map q) fun b => special_arcIdeal arc ▸ (hq b).presents t
  have thin (g) (m : g ∈ G) (δ) (d : δ ∈ S.box) (n) (U : Tors (C n)) (t : Thin U) : (red M U).el.Good (δ + g) :=
    ((spec g m).2 δ (S.box_le d)).2 n U _ (redMap q U).el fun b => special_arcIdeal arc ▸ (hq b).presents t
  have good {g} (m : ∀ j : ℕ, g + j • h ∈ G) : (𝓣.mod M).Good g := 𝓣.good hh (fun j => lat _ (m j)) fun j => thin _ (m j)
  refine ⟨lat, ?_⟩
  replace lat := eventually_of_mem hG lat
  obtain ⟨E, isReg, ⟨u⟩⟩ := 𝓣.exists_sat hh lat (up.mono fun _ => good)
  have pres := up.mono fun _ m => (u.presents (good m)).2
  have lift : IsLift B a h c (fun g => len (E.obj g)) E := by
    refine ⟨fun b b' x => u.act_eq hh.ample lat pres (SetLike.algebraMap_mem_graded P.deg x) P.one_mem (fun b b' => ?_) b b',
      fun b b' v => u.act_eq hh.ample lat pres (B.eqn_mem v) (B.lead_mem _) (on v) b b', u.saturated, isReg,
      fun j => (u.presents (good (zero_add (c • h) ▸ reg j))).1, fun i l j => (H_eq_bot_iff_of_isoOn u.iso i).1 ?_, fun _ => le_rfl⟩
    · rw [Algebra.algebraMap_eq_smul_one]
      exact (congrArg (M.act b b') ((Algebra.linearMap P.A O.B).map_smul_of_tower x 1)).trans (lin.out ..)
    · refine 𝓣.H_eq_bot hh lat (eventually_of_mem hG thin) (fun δ d n U t => ?_) i l
      rw [show δ + (-(c • h) - j • h) = δ - (c + j) • h by module]
      exact deep _ le_self_add δ d n U _ (redMap q U).el fun b => special_arcIdeal arc ▸ (hq b).presents t
  have near' : E.RegularNear π.Z := regularNear_of_flat E (lift.flatOn arc dom hh smooth)
  have killed {T : π.Piece} {J} [P.Homog J] (z : P.zeros J ⊆ T.base) :=
    near T (flatLimit B a J) (fun _ l => z (le_flatLimit.trans l)) (ideal_le_flatLimit arc)
  have tint (T : π.Piece) (J) [P.Homog J] (z : P.zeros J ⊆ T.base) :=
    have := near'.out (P.O.quot J) (T.cyclic J z).supp_subset
    exists_auxiliaryFunction (u := u) H arc ray (fun n U => red_glue L U ▸ ((L n).flat _).mono fun _ m => (z m).elim fun _ => T.mem_Z) hq lat pres (patch L hh.ample z)
      ((killed z).1.weights L hh.ample ray arc)
  choose e tint rules ranks using tint
  obtain ⟨K, hK⟩ := exists_colouring e rules (fun T J _ z => bounded_of_ray (g := 0) (tint T J z).some.sat.saturated hh.ample <|
      (eventually_far.1 (ranks T J z) 0).frequently.mono fun n r => by simpa only [r] using (killed z).2 _) fun γ T T' J J' _ _ z z' l le A => by
    have := near'.out (P.O.quot J') (T'.cyclic J' z').supp_subset
    have := fun n => hasSat_quot (L n) z'
    let w : (T.cyclic J z).V ⟶ (T'.cyclic J' z').V := shrink l
    refine (tint T J z).some.natural (tint T' J' z').some l (glueMap fun n => nearMap (L n) w)
      (hom_ext fun b => Fam.hom_ext fun n U => (GrMod.congr_app (toCyclic_secMap J ((L n).sheaf.obj ((Tors.forget _).obj U)) l) b :))
      (hom_ext fun b => Fam.hom_ext fun n U => ?_)
    have := ((L n).colouring ((Tors.forget _).obj U)).isMap (γ := γ) (u := w.hom) (by
      rw [Covering.Compact.IsMap, inf_eq_right.2 le]; exact (supp_subset_of_injective (Submodule.subtype _) Subtype.val_injective).trans (T'.cyclic J' z').supp_le) (hom_mem w b) A
    rwa [← secMap_app] at this
  refine ⟨⟨E, u, K, lat, pres, fun T J _ z => hK T J z ▸ tint T J z⟩, lift, fun T J _ z => ?_⟩
  filter_upwards [ranks T J z, far_le_large hh (near'.out _ (T.cyclic J z).supp_subset).out] with g r good A
  rw [K.euler_of_good_tensor A good, hK, r]

variable {L} (τ : 𝓣.T ⟶ 𝓣'.T)

def natMod (M : GrMod O.deg (Fam C)) : 𝓣.mod M ⟶ 𝓣'.mod M :=
  (twists M).descHom 𝓣.T _ (fun g => ((twists M).of 𝓣'.T g).comp (τ.app _).hom.toAddMonoidHom)
    (fun _ _ _ hx m => (congrArg _ (τ.naturality_apply _ m)).trans ((twists M).of_act 𝓣'.T hx _)) fun _ _ => of_mem ..

omit [P.Projective] in
@[simp] theorem natMod_of (g m) : natMod τ M ((twists M).of 𝓣.T g m) = (twists M).of 𝓣'.T g (τ.app _ m) := descHom_of ..

omit [P.Projective] in
theorem natMod_map (f : M ⟶ N) (m) : natMod τ N (𝓣.map f m) = 𝓣'.map f (natMod τ M m) :=
  mod_induction (fun g m => by rw [modMap_of, natMod_of, natMod_of, modMap_of, τ.naturality_apply]) (fun _ _ a b => by simp only [map_add, a, b]) m

theorem exact_of_far (hh : P.Ample h) {K M : P.Mod} (f : K ⟶ M) (S : Submodule P.A M) [M.Homog S] (a : P.SaturatedOn .univ K) (b : P.SaturatedOn .univ M)
    (mem : ∀ x, f x ∈ S) (e : ∀ᶠ g in far h, (∀ x ∈ K.deg g, f x = 0 → x = 0) ∧ ∀ y ∈ M.deg g, y ∈ S → ∃ x, f x = y) :
    Function.Injective f.hom ∧ ∀ y ∈ S, ∃ x, f x = y := by
  let u : K ⟶ M.sub S := ⟨f.hom.codRestrict S mem, f.map_mem⟩
  have iso : P.IsoOn .univ u.hom := isoOn_of_presents hh (e.mono fun g e => ⟨fun y d => (Mod.exists_preimage f d (e.2 y.1 d y.2)).imp fun _ => .imp_right Subtype.ext,
    fun x d => ⟨fun z => e.1 x d (congrArg Subtype.val z), fun z => (congrArg _ (z : x = 0)).trans (map_zero _)⟩⟩)
  obtain ⟨v, w⟩ := a.exists_hom iso (𝟙 K)
  exact ⟨fun x y e => (w x).symm.trans ((congrArg v.hom (Subtype.ext e)).trans (w y)), fun y m => ⟨v ⟨y, m⟩,
    LinearMap.congr_fun (b.hom_ext (u := f.hom ∘ₗ v.hom) (v := S.subtype) iso.surj fun x => congrArg f.hom (w x)) ⟨y, m⟩⟩⟩

namespace Assembled

variable {q : (glue fun n => (L n).module) ⟶ M} (E : Assembled L a h 𝓣 q) (F : Assembled L a h 𝓣' q)

theorem _root_.ArthurParameters.Tower.exists_satHom {E F : P.Sheaf D} (u : 𝓣.Sat M E) (v : 𝓣'.Sat N F) (f : M ⟶ N) :
    ∃ f' : E ⟶ F, ∀ m, f'.el (u.hom m) = v.hom (𝓣'.map f (natMod τ M m)) := by
  obtain ⟨x, e⟩ := v.saturated.exists_hom u.iso (natMod τ M ≫ 𝓣'.map f ≫ v.hom)
  replace e (m) : x (u.hom m) = v.hom (𝓣'.map f (natMod τ M m)) := e m
  have op r m : natMod τ M ((twists M).op 𝓣.T r m) = (twists M).op 𝓣'.T r (natMod τ M m) :=
    mod_induction (fun g m => by rw [op_of, natMod_of, natMod_of, op_of, map_smul]) (fun _ _ a b => by simp only [map_add, a, b]) m
  refine ⟨GrMod.ofElementMap x fun r => LinearMap.congr_fun (v.saturated.hom_ext (u := (E.op _ r ≫ x).hom) (v := (x ≫ F.op _ r).hom) u.iso.surj fun m => ?_),
    by simpa only [GrMod.Hom.el, GrMod.modMap_ofEl]⟩
  simp only [Mod.hom_comp, LinearMap.comp_apply, ← u.op, e, ← v.op, op, GrMod.modMap_op]

def hom : E.E ⟶ F.E := (exists_satHom τ E.sat F.sat (𝟙 M)).choose

theorem hom_sat (m) : (hom τ E F).el (E.sat.hom m) = F.sat.hom (natMod τ M m) := ((exists_satHom τ E.sat F.sat (𝟙 M)).choose_spec m).trans (by rw [𝓣'.map_id])

def of (g) : 𝓣.T.obj ((twists M).obj g) →+ E.E.el := E.sat.hom.hom.toAddMonoidHom.comp ((twists M).of 𝓣.T g)

theorem hom_of (g m) : (hom τ E F).el (E.of g m) = F.of g (τ.app _ m) := (hom_sat ..).trans (congrArg _ (natMod_of ..))

theorem ext {f f' : E.E ⟶ F.E} (e : ∀ g m, f.el (E.of g m) = f'.el (E.of g m)) : f = f' :=
  hom_ext_el (LinearMap.congr_fun (F.sat.saturated.hom_ext E.sat.iso.surj (mod_induction e fun _ _ a b => by simp only [map_add, a, b])))

theorem eventually : ∀ᶠ g in far h, (∀ m, E.of g m = 0 → m = 0) ∧ ∀ x ∈ E.E.el.deg g, ∃ m, E.of g m = x := E.pres.mono fun g p =>
  ⟨fun m z => (of_eq_zero ..).1 ((p.ker _ (of_mem ..)).1 z), fun x d => by
    obtain ⟨_, e, rfl⟩ := p.onto x d
    exact ((mem_deg ..).1 e).imp fun _ => congrArg _⟩

theorem natural [Epi q] (V : π.Compact) (A) : E.K.e V A ≫ (hom τ E F).sec V.V = (hom τ E F).sec V.V ≫ F.K.e V A := by
  have := E.K.regular; have := F.K.regular
  have comp {E F G : P.Sheaf D} (f : E ⟶ F) (g : F ⟶ G) (m) : (f ≫ g).el m = g.el (f.el m) := congr($(modMap_comp (FreydMitchellEmbedding D) f g) m)
  obtain ⟨J, _, z, le⟩ : ∃ (J : Ideal P.A) (_ : P.Homog J), P.zeros J ⊆ V.piece.base ∧ J ≤ Module.annihilator P.A V.V :=
    ⟨_, inferInstance, supp_eq_zeros.symm.trans_subset V.supp_le, le_rfl⟩
  let U := V.piece.cyclic J z
  have := E.K.regular.out _ U.supp_subset; have := F.K.regular.out _ U.supp_subset
  have key m : ((hom τ E F).sec U.V).el ((E.K.e U A).el m) = (F.K.e U A).el (((hom τ E F).sec U.V).el m) := by
    obtain ⟨⟨t⟩, ⟨t'⟩⟩ := And.intro (E.nonemptyGlueMapData _ J z) (F.nonemptyGlueMapData _ J z)
    obtain ⟨w, hw⟩ := IsQuot.exists_hom t.quot t'.inr fun b => (t'.quot b).kills
    have := (epi_iff t.inr).2 (t.quot · |>.epi)
    have inl : t.inl ≫ w = t'.inl := by rw [← cancel_epi q, reassoc_of% t.comm, hw, t'.comm]
    have col : t.col A ≫ w = w ≫ t'.col A := by rw [← cancel_epi t.inr, reassoc_of% t.inr_col, reassoc_of% hw, hw, t'.inr_col]
    obtain ⟨f, hf⟩ := exists_satHom τ t.sat t'.sat w
    obtain rfl : f = (hom τ E F).sec (P.O.quot J) := hom_ext_el <| LinearMap.congr_fun <| t'.sat.saturated.hom_ext (f := 𝓣.map t.inl ≫ t.sat.hom)
      (t.sat.iso.surj.comp t.surj) fun m => (hf _).trans (.trans (by
        rw [natMod_map, ← 𝓣'.map_comp, inl, t'.sat_inl, ← hom_sat τ E F, toCyclic_apply, toCyclic_apply]
        exact (sec_sectionOfElement (hom τ E F) (V' := P.O.quot J) (_ ⊗ₜ _)).symm) (congrArg _ (t.sat_inl m).symm))
    exact LinearMap.congr_fun (t'.sat.saturated.hom_ext (u := ((hom τ E F).sec (P.O.quot J)).el.hom ∘ₗ (E.K.e U A).el.hom)
      (v := (F.K.e U A).el.hom ∘ₗ ((hom τ E F).sec (P.O.quot J)).el.hom) t.sat.iso.surj fun m => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, t.sat_col, hf, hf, t'.sat_col, natMod_map, ← 𝓣'.map_comp, col, 𝓣'.map_comp]) m
  refine hom_ext_el (LinearMap.congr_fun (sec_ext fun v m => ?_))
  induction v using V.V.induction with
  | add _ _ a b => simp only [TensorProduct.add_tmul, map_add, a, b]
  | mem g v d =>
  obtain ⟨w, rfl⟩ := (cyclic_quot J).exists_mul le v
  have map : U.IsMap 1 V w := by
    rw [Covering.Compact.IsMap, one_smul, inf_idem]; exact (supp_subset_of_injective (Submodule.subtype _) Subtype.val_injective).trans V.supp_le
  have lin x : ((hom τ E F).sec V.V).el (E.E.secLin w x) = F.E.secLin w (((hom τ E F).sec U.V).el x) :=
    LinearMap.congr_fun (sec_ext (f := ((hom τ E F).sec V.V).el.hom ∘ₗ E.E.secLin w) (f' := F.E.secLin w ∘ₗ ((hom τ E F).sec U.V).el.hom) fun v m => by
      simp only [LinearMap.comp_apply]; rw [secLin_sectionOfElement, sec_sectionOfElement, sec_sectionOfElement, secLin_sectionOfElement]; rfl) x
  rw [show E.E.sectionOfElement V.V (w (Submodule.Quotient.mk 1) ⊗ₜ m) = E.E.secLin w (E.E.sectionOfElement U.V (Submodule.Quotient.mk 1 ⊗ₜ m)) by rw [secLin_sectionOfElement]; rfl, comp, comp,
    ← one_smul Γ A, ← E.K.natural _ _ ((cyclic_quot J).mem_homDeg d) map, lin, lin, key, F.K.natural _ _ ((cyclic_quot J).mem_homDeg d) map]

end Assembled

end

end ArthurParameters.Tower
