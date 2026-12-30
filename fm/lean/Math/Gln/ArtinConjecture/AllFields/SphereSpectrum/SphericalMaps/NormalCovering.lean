import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.CanonicalLift
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.EquivariantSplitting
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [Fact p.Prime] {N N' Γ Γ' G V W A B : Type} [Group N] [Group N'] [Group Γ] [Group Γ'] [Group G] [AddCommGroup A] [Module (ZMod p) A] [Mean p A]
  [AddCommGroup B] [Module (ZMod p) B] [Mean p B] {Φ : Sys (ZMod p) Γ V A} {Ψ : Sys (ZMod p) Γ' W B}
open ArtinSoluble.Z.K hiding ExactAt cob

@[simps -fullyApplied act map sub null] def _root_.ArtinAllFields.Ch.Sys.HasMeans.fam (v : Φ.HasMeans p) : Fam p V fun _ : SingleObj Γ => A where
  act γ := Φ.act γ
  act_id _ := v.act_one
  act_comp _ _ := v.act_mul _ _
  map γ := .mk' (Φ.ρ γ) (v.lin _).1
  map_id _ := v.ρ_one
  map_comp _ _ := v.ρ_mul _ _
  isMean := v.isMean
  sub _ s := (Φ.sub s).toAddSubgroup
  null _ s := (Φ.null s).toAddSubgroup
  sub_anti _ := v.sub_anti
  null_anti _ := v.null_anti
  sub_act γ s _ := v.sub_act γ s
  null_act γ s _ a _ := v.null_act γ s a
  pair _ := v.pair

theorem _root_.ArtinAllFields.Ch.Sys.IsMap.famHom {r : Γ' →* Γ} {π f} (h : Ψ.IsMap Φ r π f) (w : Ψ.HasMeans p) (v : Φ.HasMeans p)
    (me : ∀ s, s ≠ [] → ∀ x : Fin p → B, (∀ k, x k ∈ Ψ.sub s) → f (mean x) - mean (fun k => f (x k)) ∈ Φ.null (s.map π)) :
    w.fam.Hom v.fam r.toFunctor π fun _ _ => f :=
  ⟨h.act, fun _ => h.sub, fun _ => h.null, fun x s n a ha b hb => by simp [(h.lin s n).add a ha b hb], by simp,
    fun γ s n a m => show f (Ψ.ρ γ a) - Φ.ρ (r γ) (f a) ∈ _ by simp [h.eqv γ s n a m], fun _ => me⟩

structure IsGrpExt (ι : N →* Γ) (q : Γ →* G) : Prop where
  inj : Injective ι
  ex : ι.range = q.ker
  surj : Surjective q

variable {ι : N →* Γ} {q : Γ →* G} {n : ℕ}

theorem sys_desc_eq {M : Type} [AddCommGroup M] [Module (ZMod p) M] {η} (T : Φ.Ch →ₗ[ZMod p] M) (h : ∀ s, ∀ a ∈ Φ.sub s, T (Φ.of s a) = η s a) : Φ.desc η = T := by
  have e : ∃ T : Φ.Ch →ₗ[ZMod p] M, ∀ s, ∀ a ∈ Φ.sub s, T (Φ.of s a) = η s a := ⟨T, h⟩
  exact (dif_pos e).trans (Sys.hom_ext fun s _ a m => (e.choose_spec s a m).trans (h s a m).symm)

namespace IsGrpExt
variable (x : IsGrpExt ι q) (v : Φ.HasMeans p)

theorem triv (x : IsGrpExt ι q) (γ) : q (ι γ) = 1 := x.ex.le ⟨γ, rfl⟩

def deck : Representation (ZMod p) G (Φ.res ι).Ch := (v.exists_deck ι q x.inj x.ex x.surj).choose

theorem deck_isHom : ∀ g, IsHom 0 (x.deck v g) := x.surj.forall.2 fun γ => ((v.exists_deck ι q x.inj x.ex x.surj).choose_spec γ).2.1

theorem deck_of (γ s a) : x.deck v (q γ) ((Φ.res ι).of s a) = (Φ.res ι).of (s.map (Φ.act γ)) (Φ.ρ γ a) :=
  ((v.exists_deck ι q x.inj x.ex x.surj).choose_spec γ).2.2 s a

abbrev cx : Cx p (SingleObj G) :=
  { Dg.ofRep (x.deck v) with M := fun _ => (Φ.res ι).Ch, isDG := fun _ => (v.res ι x.inj).isDifferentialGraded₂, isHom := x.deck_isHom v }

theorem mapCo : v.fam.MapCo q.toFunctor (x.cx v) 0 fun _ => (Φ.res ι).of :=
  ⟨⟨fun _ => ⟨by simp, fun s _ => ((Φ.res ι).isCo_of.lin s).add, fun _ _ _ _ z => Sys.of_null z⟩, fun _ _ _ _ _ => Sys.of_mem (by simp),
    fun γ s _ a _ => (x.deck_of v γ s a).symm⟩, fun _ _ _ _ => (v.res ι x.inj).d_of⟩

def proj (_ : IsGrpExt ι q) (v : Φ.HasMeans p) (j) : v.fam.FamilyChains j →ₗ[ZMod p] (Φ.res ι).Ch := (v.fam.sys j).desc (Φ.res ι).of

theorem proj_of (j) {s a} (m : a ∈ Φ.sub s) : x.proj v j (v.fam.of j s a) = (Φ.res ι).of s a := ((x.mapCo v).co j).desc_of m

theorem isKan : IsKan q.toFunctor v.fam.cx (x.cx v) fun j => x.proj v j :=
  v.fam.isKan_orbits (isQuot_of_exact ι q x.inj x.ex x.surj) (Φ := fun _ => Φ.res ι)
    (fun _ => ⟨v.res ι x.inj, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => .rfl, fun _ _ => .rfl⟩) (fun _ => .refl _) (x.mapCo v).isMap
    fun j _ _ _ => x.proj_of v j

theorem exists_desc {Y : Cx p (SingleObj G)} {e g} (h : IsMap q.toFunctor v.fam.cx Y e g) :
    ∃ T : (Φ.res ι).Ch →ₗ[ZMod p] Y.M (SingleObj.star G), IsMap (𝟭 _) (x.cx v) Y e (fun _ => T) ∧ ∀ j z, T (x.proj v j z) = g j z := by
  have k := Fam.mapCo_of_isMap (η := fun j s a => g j (v.fam.of j s a)) h (by simp [h.map_zero]) fun _ _ _ _ _ => rfl
  have c := (k.co (SingleObj.star Γ)).sys
  have co : (Φ.res ι).IsCo fun s a => g (SingleObj.star Γ) (v.fam.of _ s a) := ⟨c.nil, c.lin, c.null, fun γ s a m _ => by
    by_cases n : s = []; · simp [n]
    exact (k.nat (i := SingleObj.star Γ) (ι γ) s n a m).trans ((congrArg (Y.map · _) (x.triv γ)).trans (Y.map_id _ _))⟩
  have e (j) : ∀ z, (Φ.res ι).desc (fun s a => g (SingleObj.star Γ) (v.fam.of _ s a)) (x.proj v j z) = g j z :=
    Fam.ext _ _ (by simp) (h.add j) fun s _ a m => by rw [x.proj_of v j m]; exact co.desc_of m
  have Q := isQuot_of_exact ι q x.inj x.ex x.surj
  exact ⟨_, (x.mapCo v).isMap.of_surjective Q.obj Q.full
    (fun j => Sys.Ch.ind (fun _ _ m => ⟨_, x.proj_of v j m⟩) fun _ _ => (LinearMap.range (x.proj v j)).add_mem) (h.congr fun j z => (e j z).symm), e⟩

theorem exists_trace {t : List V → A → ZMod p} (h : (Φ.res ι).IsTrace n t ⊤) : ∃ (χ : G →* (ZMod p)ˣ) (T : (Φ.res ι).Ch →ₗ[ZMod p] ZMod p),
    (∀ g z, T (x.deck v g z) = χ g * T z) ∧ (∀ k ≠ (n : ℤ), ∀ z ∈ DifferentialGrading.X k, T z = 0) ∧ (∀ z, T (d z) = 0) ∧ ∀ z, d z = 0 → T z = (Φ.res ι).desc t z := by
  have w := v.res ι x.inj
  have deg {k : ℤ} {z} (ne : k ≠ n) : z ∈ DifferentialGrading.X k → (Φ.res ι).desc t z = 0 :=
    Sys.mem_of_deg (S := ⊥) _ fun s a m l => (h.desc_of m).trans (h.deg s (by omega) a m)
  have cl : ∀ z, (Φ.res ι).desc t (d z) = 0 := Sys.Ch.ind (fun s a m => (h.desc_d w m).trans (h.closed s a m)) (by simp +contextual)
  obtain ⟨H, -, eqv, sp⟩ := exists_split_cover v.1 w x.triv _ (fun _ => x.deck_isHom v _) (x.deck_of v) (g := n)
    (fun k l z m c => h.inj z c (deg (by omega) m)) n le_rfl
  obtain ⟨e, ce, one⟩ := h.surj 1 trivial
  have act (g) {z} (c : d z = 0) : (Φ.res ι).desc t (x.deck v g z) = (Φ.res ι).desc t (x.deck v g e) * (Φ.res ι).desc t z := by
    obtain ⟨y, k⟩ := h.inj (z - (Φ.res ι).desc t z • e) (by simp [c, ce]) (by simp [one])
    simpa [(x.deck_isHom v g).comm, k, sub_eq_zero, mul_comm] using cl (x.deck v g y)
  have pa : ∀ z, (Φ.res ι).desc t (w.isDifferentialGraded₂.part n z) = (Φ.res ι).desc t z :=
    w.isDifferentialGraded₂.induct (fun k z m => by rw [w.isDifferentialGraded₂.part_apply _ m]; split_ifs with e; exacts [rfl, by simp [deg e m]]) (by simp +contextual)
  have cy (z) (c : d z = 0) : ((Φ.res ι).desc t ∘ₗ (1 - H * Sys.D _) ∘ₗ w.isDifferentialGraded₂.part n) z = (Φ.res ι).desc t z := by simp [w.isDifferentialGraded₂.d_part, c, pa]
  refine ⟨MonoidHom.toHomUnits ⟨⟨fun g => (Φ.res ι).desc t (x.deck v g e), by simpa⟩, fun g k => ?_⟩, _, x.surj.forall.2 fun γ z => ?_,
    fun k ne z m => ?_, fun z => (cy _ (w.isDifferentialGraded₂.dd z)).trans (cl z), cy⟩
  · simpa using act g (z := x.deck v k e) (by simp [(x.deck_isHom v k).comm, ce])
  · refine Eq.trans ?_ (act (q γ) (z := w.isDifferentialGraded₂.part n z - H (d (w.isDifferentialGraded₂.part n z))) (by simp [sp _ (w.isDifferentialGraded₂.part_mem _ _)]))
    simp [← eqv, ← (x.deck_isHom v _).comm, (x.deck_isHom v _).deg.map_part w.isDifferentialGraded₂ w.isDifferentialGraded₂]
  · simp [w.isDifferentialGraded₂.part_apply _ m, ne]

end IsGrpExt

variable [StableData p] [Stable p]

theorem sph_twist_comap_iff {C : J → Type} [∀ j, AddCommGroup (C j)] [∀ j, Module (ZMod p) (C j)] [∀ j, Mean p (C j)] {X : MeanDiagram p C} {L : OrientedSphereDiagram p J} {u : I ⥤ J}
    {Y : Cx p I} {a : Lift Y} {e f} : Sph (𝟭 I) a (OrientedSphereDiagram.comap u L • (X.comap u).lift) e f ↔ Sph u a (L • X.lift) e f := by
  rw [← sph_comap_iff (u := u), StableData.Lift.comap_smul, X.comap_lift]

def Pic.lineTens {χ ψ : G →* (ZMod p)ˣ} (h : χ * ψ = 1) : (MeanDiagram.line χ).cx.Tens (MeanDiagram.line ψ).cx (Cx.one p _) :=
  Dg.tens (fun _ => LinearMap.lsmul (ZMod p) (ZMod p)) (fun _ => (TensorProduct.lid (ZMod p) (ZMod p)).bijective) _ _ _ fun g a b =>
    show a * b = χ g * a * (ψ g * b) by rw [mul_mul_mul_comm, ← Units.val_mul, ← MonoidHom.mul_apply, h]; exact (one_mul _).symm

theorem Pic.tens_line {χ ψ : G →* (ZMod p)ˣ} (h : χ * ψ = 1) : tens (lineTens h) (MeanDiagram.line χ).lift (MeanDiagram.line ψ).lift = (MeanDiagram.const p _ (ZMod p)).lift :=
  MeanDiagram.tens_lift _ _ (.const p _ (ZMod p)) _ fun _ => IsMean₂.mul

theorem Pic.exists_smul_line (χ : G →* (ZMod p)ˣ) (b : Lift (MeanDiagram.line χ).cx) : ∃ L : Pic p G, L • (MeanDiagram.line χ).lift = b := by
  refine ⟨tens (lineTens (mul_inv_cancel χ)) b (MeanDiagram.line χ⁻¹).lift, ?_⟩
  refine ((Stable.tens _ (SingleObj G)).assoc (lineTens (mul_inv_cancel χ)) (Cx.oneTens _) (lineTens (inv_mul_cancel χ)) (Cx.tensOne _) _ _ _
    fun _ => mul_rotate (G := ZMod p)).eq.trans ?_
  rw [tens_line, ← OrientedSphereDiagram.tens_comm, OrientedSphereDiagram.tens_one]

theorem IsGrpExt.sph_of_trace {C D : Type} [AddCommGroup C] [Module (ZMod p) C] [Mean p C] [AddCommGroup D] [Module (ZMod p) D] [Mean p D]
    (x : IsGrpExt ι q) {v : Φ.HasMeans p} {X : MeanDiagram p fun _ : SingleObj G => C} {Y : MeanDiagram p fun _ : SingleObj G => D} {L M : Pic p G} {c : List V → A → C}
    (tr : (Φ.res ι).IsTrace n c ⊤) (φ : C →+ D) (nat : ∀ {i j} (γ : i ⟶ j) a, φ (X.map γ a) = Y.map γ (φ a))
    (h : v.fam.Spherical (X.comap q.toFunctor) (Pic.comap q L) n fun _ => c)
    (k : v.fam.Spherical (Y.comap q.toFunctor) (Pic.comap q M) n fun _ s a => φ (c s a)) : Sph (𝟭 _) (L • X.lift) (M • Y.lift) 0 fun _ => φ := by
  have s := (sph_twist_comap_iff (X := X) (u := q.toFunctor)).1 h.sph
  obtain ⟨T, mT, eT⟩ := x.exists_desc v s.isMap
  have sT := (x.isKan v).sph ((x.isKan v).sph_lift _) mT (s.congr fun j z => (eT j z).symm)
  have m : IsMap (𝟭 _) X.cx Y.cx 0 fun _ => φ := Dg.isMap _ (fun _ => φ.map_add) nat
  refine sT.cancel_source (n := -n) (fun _ => ?_) m ((x.isKan v).sph ((x.isKan v).sph_lift _) (mT.comp m) ((sph_twist_comap_iff.1 k.sph).congr fun j z => ?_))
  · obtain rfl : (Φ.res ι).desc c = T := sys_desc_eq (M := C) T fun s a m => by
      rw [← x.proj_of v (SingleObj.star _) m]
      exact (eT _ _).trans ((h.ev_of m).trans (ite_eq_left_iff.2 fun l => (tr.deg s l a m).symm))
    exact ⟨fun z _ c k => tr.inj z c k.symm, fun r _ => (tr.surj r trivial).imp fun z k => ⟨0, k.1, k.2.trans (add_zero _).symm⟩⟩
  · rw [eT]
    exact Fam.ext (M := D) _ (fun z => φ (v.fam.ev n (fun _ => c) j z)) (by simp) (by simp) (fun s _ a m => by rw [k.ev_of m, h.ev_of m, apply_ite φ, map_zero]) z

theorem IsGrpExt.spherical_of_pull {ι' : N' →* Γ'} {r : Γ' →* Γ} {π f} {C : Type} [AddCommGroup C] [Module (ZMod p) C] [Mean p C]
    {X : MeanDiagram p fun _ : SingleObj G => C} {L : Pic p G} {c : List V → A → C} {w : Ψ.HasMeans p} {v : Φ.HasMeans p} (x : IsGrpExt ι q)
    (x' : IsGrpExt ι' (q.comp r)) (h : w.fam.Hom v.fam r.toFunctor π fun _ _ => f) (qi : IsQuasiIsomorphism ((Ψ.res ι').map (Φ.res ι) π f))
    (co : v.fam.IsCocycle (X.comap q.toFunctor).toDg n fun _ => c)
    (s : w.fam.Spherical (X.comap (q.comp r).toFunctor) (Pic.comap (q.comp r) L) n fun _ s a => c (s.map π) (f a)) :
    v.fam.Spherical (X.comap q.toFunctor) (Pic.comap q L) n fun _ => c := by
  obtain ⟨T, mT, eT⟩ := x.exists_desc v ((isMap_comap (Y := X.cx)).1 co.isMap)
  have k : Sph (q.comp r).toFunctor _ _ 0 _ := h.sph.comp ((x.isKan v).sph_lift _)
  obtain ⟨U, mU, eU⟩ := x'.exists_desc w k.isMap
  rw [show (Ψ.res ι').map (Φ.res ι) π f = U from sys_desc_eq U fun s a m => by
    by_cases z : s = []; · simp [z]
    rw [← x'.proj_of w (SingleObj.star _) m, eU, h.chainMap_of₂ m]
    exact x.proj_of v _ (h.sub (SingleObj.star _) s z a m)] at qi
  have sU := (x'.isKan w).sph ((x'.isKan w).sph_lift _) mU (k.congr fun j z => (eU j z).symm)
  have sT := sU.cancel_source (n := -n) (fun _ => qi) mT <| (x'.isKan w).sph ((x'.isKan w).sph_lift _) (mU.comp mT) <|
    (sph_twist_comap_iff.1 s.sph).congr fun j => Fam.ext (M := C) _ (fun z => T (U (x'.proj w j z))) (by simp) (T ∘ₗ U ∘ₗ x'.proj w j).map_add fun t z a m => by
      rw [eU, eT, s.ev_of m, h.chainMap_of₂ m, co.ev_of (h.sub j t z a m), List.length_map]
  exact ⟨co, sph_twist_comap_iff.2 ((((x.isKan v).sph_lift _).post sT).congr eT)⟩

theorem IsGrpExt.exists_spherical (x : IsGrpExt ι q) (v : Φ.HasMeans p) {t : List V → A → ZMod p} (h : (Φ.res ι).IsTrace n t ⊤) (M : Pic p Γ) :
    ∃ (χ : G →* (ZMod p)ˣ) (L : Pic p G) (c : _), v.fam.Spherical (.line (χ.comp q)) (M * Pic.comap q L) n (fun _ => c) ∧
      (Φ.res ι).IsTrace n c ⊤ ∧ ∀ z, d z = 0 → (Φ.res ι).desc c z = (Φ.res ι).desc t z := by
  obtain ⟨χ, T, eqv, deg, cl, cy⟩ := x.exists_trace v h
  have e : (Φ.res ι).desc (fun s a => T (Sys.of _ s a)) = T := sys_desc_eq T fun _ _ _ => rfl
  have inj (z c) (k : T z = 0) := h.inj z c ((cy z c).symm.trans k)
  have su (r) : ∃ z, d z = 0 ∧ T z = r := (h.surj r trivial).imp fun z k => ⟨k.1, (cy z k.1).trans k.2⟩
  have m : IsMap (𝟭 _) (x.cx v) (MeanDiagram.line χ).cx (-n) fun _ => T :=
    Dg.isMap_to _ (fun _ => T.map_add) eqv (fun _ k z m => or_iff_not_imp_left.2 fun _ => deg k (by omega) z m) fun _ => cl
  obtain ⟨b, s⟩ := (Stable.cat _ (SingleObj G) (SingleObj G)).exists_target ((x.isKan v).lift (M⁻¹ • v.fam.lift)) m fun _ =>
    ⟨fun z _ c k => inj z c k.symm, fun r _ => (su r).imp fun z k => ⟨0, k.1, k.2.trans (add_zero _).symm⟩⟩
  obtain ⟨L, rfl⟩ := Pic.exists_smul_line χ b
  have k := (sph_twist_comap_iff.2 (((x.isKan v).sph_lift _).post s (zero_add _))).twist' M
  rw [smul_inv_smul, smul_smul] at k
  exact ⟨χ, L, fun s a => T (Sys.of _ s a), .of_sph k fun j s _ a m => congrArg T (x.proj_of v j m),
    ⟨(Φ.res ι).isCo_of.post T, fun s l a _ => deg (s.length - 1) (by omega) _ (Sys.of_mem (by simp)), by simp,
      fun s a m => by rw [← map_cob, ← (v.res ι x.inj).d_of m, cl], by rwa [e], by rw [e]; exact fun r _ => su r⟩, by rwa [e]⟩

theorem Pic.eq_one_of_sph {χ χ' : G →* (ZMod p)ˣ} {L : Pic p G} {g : ZMod p → ZMod p}
    (h : Sph (𝟭 _) (MeanDiagram.line χ).lift (L • (MeanDiagram.line χ').lift) 0 fun _ => g) (ne : g 1 ≠ 0) : χ = χ' ∧ L = 1 := by
  have e (r : ZMod p) : g r = r * g 1 := (congrArg g (mul_one r).symm).trans (h.isMap.map_smul (SingleObj.star G) r (1 : ZMod p))
  obtain rfl : χ = χ' := MonoidHom.ext fun γ => Units.ext <| mul_right_cancel₀ ne <|
    (e _).symm.trans ((congrArg g (mul_one _).symm).trans (h.isMap.nat (i := SingleObj.star G) (j := SingleObj.star G) γ (1 : ZMod p)))
  have k := ((h.smul (g 1)⁻¹).congr fun _ (r : ZMod p) => show (g 1)⁻¹ * g r = r by rw [e r]; field_simp).eq
  have t := Pic.tens_line (p := p) (mul_inv_cancel χ)
  refine ⟨rfl, Eq.trans ?_ t⟩
  rw [k, smul_tens, t, OrientedSphereDiagram.smul_unit]

end ArtinAllFields.SphereSpectrum
