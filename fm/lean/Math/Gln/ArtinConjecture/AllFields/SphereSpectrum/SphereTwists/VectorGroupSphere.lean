import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.AdelicTrace
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
variable {p n : ℕ} [Fact p.Prime] {N Γ G V A B C Y : Type} [Group N] [Group Γ] [Group G] [AddCommGroup A] [Module (ZMod p) A]
  [AddCommGroup B] [Module (ZMod p) B] [AddCommGroup C] [Module (ZMod p) C] [TopologicalSpace Y] [T2Space Y]
  {Q H : Type} [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [T2Space Q] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {r : Representation ℤ H Q} (D : Frame p r)

theorem Tr.equiv {Φ : Sys (ZMod p) N V A} {c c'} (h : Tr Φ n c) (F : B →ₗ[ZMod p] C) (b : Bijective F) (e : ∀ s a, F (c s a) = c' s a) : Tr Φ n c' := by
  rw [Tr, show cut n c' = fun s a => F (cut n c s a) by ext; simp [cut, apply_ite F, e]]
  have co : Φ.IsCo fun s a => F (cut n c s a) := ⟨by simp [cut], fun s => linOn_of_add fun a x b y => by rw [(h.lin s).add a x b y, map_add],
    fun s a m z => by simp [h.1.3 s a m z], fun γ s a x y => congrArg F (h.1.4 γ s a x y)⟩
  have : Φ.desc (fun s a => F (cut n c s a)) = F ∘ₗ Φ.desc (cut n c) := Sys.hom_ext fun s _ a m => by simp [co.desc_of m, h.desc_of m]
  exact ⟨co, fun s l => by simp [cut, l], by simp, fun s a m => by rw [← ArtinSoluble.Z.K.map_cob, h.closed s a m, map_zero],
    fun x cl z => h.inj x cl (b.1 (by simpa [this] using z)), b.2.forall.2 fun a _ => (h.surj a trivial).imp fun x k => by simp [this, k]⟩

variable (p) in
structure ActsByDenseTranslations (w : Γ →* Aff r) (Δ : Subgroup Γ) : Prop where
  vec : IsVec p Δ
  lin : ∀ x : Δ, (w x).g = 1
  dense : DenseRange fun x : Δ => (w x).v

theorem ActsByDenseTranslations.aff {Δ : Type} [AddCommGroup Δ] {r' : Representation ℤ Γ Δ} (f : Γ →* H) (τ : Δ →+ Q) (e) (div : Bijective fun x : Δ => p • x) (de : DenseRange τ) :
    ActsByDenseTranslations p (Aff.map (r := r) f τ e) (Aff.lin r').ker := ⟨Aff.isVec div, fun x => by simp, de.mono (Set.range_subset_iff.2 fun x => ⟨⟨⟨x, 1⟩, rfl⟩, rfl⟩)⟩

variable (r) in
abbrev Aff.along (f : Γ →* H) : Aff (r.comp f) →* Aff r := Aff.map f (.id Q) fun _ _ => rfl

namespace Frame

include D in
theorem profinite : LocallyCompactSpace Q ∧ TotallyDisconnectedSpace Q := let ⟨_, h⟩ := D.adic; have := h.group; ⟨h.compact, inferInstance⟩

def ctr (s : List (Aff r)) : Sc p (Y × Q) →ₗ[ZMod p] Sc p Y := D.ptr (s.map (.const Y))

@[simp] theorem ctr_apply_eq_tr_slice (s f) (y : Y) : (D.ctr s f).1 y = D.tr s (Sc.slice y f) := by simp [ctr, comp_def]

section
variable {act : Γ → V → V} {ρ : ModPRepresentation p Γ A} {w : Γ →* Aff r} {Δ : Subgroup Γ} [Nonempty V] (v : (cst act ρ).Valid) (h : ActsByDenseTranslations p w Δ)
  (fr : V → Aff r) (hfr : ∀ γ i, fr (act γ i) = w γ * fr i)
include v h hfr

theorem tr_prod [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y] (E : A →ₗ[ZMod p] Sc p (Y × Q)) (b : Bijective E)
    (e : ∀ (γ : Δ) a y x, (E (ρ γ a)).1 (y, D.act.f (w γ) x) = (E a).1 (y, x)) : Tr ((cst act ρ).res Δ.subtype) D.g fun s a => D.ctr (s.map fr) (E a) := by
  simp only [ctr, List.map_map]
  exact D.isTrace (v.res Δ.subtype Δ.subtype_injective) h.vec E (by simp) (fun _ => b.bijOn_univ) (fun _ => rfl) (fun γ _ => (w γ).v) (fun _ => h.dense)
    (fun γ _ a _ y x => by simpa [h.lin] using e γ a y x) _ fun γ i _ => (hfr _ _).trans (congrArg (· * _) (Aff.ext rfl (h.lin γ)))

theorem tr_one (E : A →ₗ[ZMod p] Sc p Q) (b : Bijective E) (e : ∀ (γ : Δ) a x, (E (ρ γ a)).1 (D.act.f (w γ) x) = (E a).1 x) :
    Tr ((cst act ρ).res Δ.subtype) D.g fun s a => D.tr (s.map fr) (E a) :=
  (D.tr_prod (Y := Unit) v h fr hfr (Sc.pull (.punitProd Q) ∘ₗ E) ((Sc.pull_bij _).comp b) fun γ a _ => e γ a).equiv (.proj () ∘ₗ Submodule.subtype _)
    ⟨fun _ _ e => Subtype.ext (funext fun _ => e), fun a => ⟨⟨fun _ => a, .const _, .of_compactSpace _⟩, rfl⟩⟩ fun _ _ => D.ctr_apply_eq_tr_slice _ _ _
end

variable [StableData p] [Stable p]

theorem exists_tw : ∃ L : Pic p H, Sp (bar (D.act.rep p)) ((line p D.χ).comp (Aff.lin r)) (Pic.comap (Aff.lin r) L) D.g fun s => D.tr s := by
  have t : Tr ((bar (D.act.rep p)).res (Aff.lin r).ker.subtype) D.g fun s => D.tr s := by
    simpa using D.tr_one (w := .id _) (bar_valid (D.act.rep p)) (ActsByDenseTranslations.aff (r' := r) (.id H) (.id Q) (fun _ _ => rfl) D.div denseRange_id) id (fun _ _ => rfl)
      .id bijective_id fun γ => D.act.rep_f γ
  have co : Coc (bar (D.act.rep p)) ((line p D.χ).comp (Aff.lin r)) D.g fun s => D.tr s :=
    ⟨bar_valid _, fun _ _ _ _ _ _ => map_add _ _ _, by rintro _ _ _ _ rfl; exact map_zero _, fun γ s _ a _ => D.tr_sym γ s (D.act.rep_f γ a), fun s _ a _ => D.tr_closed s a⟩
  obtain ⟨L, χ, c, sp, tr⟩ := exists_gammaSpaceModel_trace Aff.lin_surj D.act.mn.bar t
  obtain ⟨φ, e, -, i⟩ := sp.isCocycle_of_spherical.exists_factor_gammaSpaceModel_iff tr co (fun _ _ => by simp)
    ((nz_iff t.1 (co.1.res _ Subtype.val_injective)).2 ((t.surj 1 trivial).imp fun _ => .imp_right ne_zero_of_eq_one))
  exact ⟨L, (i _).2 (sp.map (ActsByMeans.line (D.χ.comp (Aff.lin r))) φ (isMean_of_line φ) e)⟩

def tw : Pic p H := D.exists_tw.choose

theorem sp : Sp (bar (D.act.rep p)) ((line p D.χ).comp (Aff.lin r)) (Pic.comap (Aff.lin r) D.tw) D.g fun s => D.tr s := D.exists_tw.choose_spec

section
variable (w : Γ →* Aff r) (q : Γ →* G) (f : G →* H) (sq : ∀ γ, (w γ).g = f (q γ))
include sq

theorem sp' : Sp (bar ((D.act.comap w).rep p)) ((line p (D.χ.comp f)).comp q) (Pic.comap q (Pic.comap f D.tw)) D.g fun s => D.tr (s.map w) := by
  convert D.sp.res w using 1
  · congr 1; ext; simp
  · ext; simp [sq]
  · rw [← Pic.comap_comp, ← Pic.comap_comp, MonoidHom.ext (f := (Aff.lin r).comp w) (g := f.comp q) sq]

theorem gammaSpaceModel_prod (α : HomeomorphismAction G Y) : Sp (bar (((α.comap q).prod (D.act.comap w)).rep p)) ((tws (D.χ.comp f) (α.rep p)).comp q)
    (Pic.comap q (Pic.comap f D.tw)) D.g fun s => D.ctr (s.map w) :=
  (D.sp' w q f sq).tensor (α.comap q).mn (HomeomorphismAction.mn _) (fun _ => α.mn.tws _ _) (schwartzProdBilinear _ _ _) (LinearMap.lsmul _ _).flip isTensorProduct_schwartzProdBilinear
    (fun u v => Subtype.ext (funext fun z => IsMean₂.mul (fun i => (u i).1 z.1) fun i => (v i).1 z.2)) (fun u v => IsMean₂.smul v u) (fun _ _ _ => rfl)
    (fun _ _ _ => by ext; simp; ring) (fun _ _ => map_add _) fun s _ a b => Subtype.ext (funext fun y =>
      (D.ctr_apply_eq_tr_slice _ _ _).trans (((D.tr _).map_smul (a.1 y) b).trans (mul_comm _ _)))

theorem model [Mean p A] [Nonempty V] {act : Γ → V → V} {ρ : ModPRepresentation p Γ A} (v : (cst act ρ).HasMeans p) (h : ActsByDenseTranslations p w q.ker) (E : A →ₗ[ZMod p] Sc p Q)
    (b : Bijective E) (me : IsMean p E) (e : ∀ γ a x, (E (ρ γ a)).1 (D.act.f (w γ) x) = (E a).1 x) :
    ∃ c, Sp (cst act ρ) ((line p (D.χ.comp f)).comp q) (Pic.comap q (Pic.comap f D.tw)) D.g c ∧ Tr ((cst act ρ).res q.ker.subtype) D.g c := by
  obtain ⟨fr, hfr⟩ := v.1.exists_coord
  refine ⟨_, ?_, D.tr_one v.1 h (w ∘ fr) (fun γ i => (congrArg w (hfr γ i)).trans (w.map_mul _ _)) E b fun γ => e γ⟩
  exact (((D.sp' w q f sq).pull v (.id Γ) (cst_isMap fr E hfr fun γ a => Subtype.ext (funext fun x =>
    (congrArg _ ((D.act.comap w).f_inv γ x).symm).trans (e γ a _))) me).cast (Pic.comap_id _)).congr (by simp)
end

variable {Q₁ H₁ : Type} [AddCommGroup Q₁] [TopologicalSpace Q₁] [IsTopologicalAddGroup Q₁] [T2Space Q₁] [Group H₁] [TopologicalSpace H₁]
  [IsTopologicalGroup H₁] {r₁ : Representation ℤ H₁ Q₁} (D₁ : Frame p r₁)
  {Q₂ H₂ : Type} [AddCommGroup Q₂] [TopologicalSpace Q₂] [IsTopologicalAddGroup Q₂] [T2Space Q₂] [Group H₂] [TopologicalSpace H₂]
  [IsTopologicalGroup H₂] {r₂ : Representation ℤ H₂ Q₂} (D₂ : Frame p r₂)

theorem tw_add (f : G →* H) (f₁ : G →* H₁) (f₂ : G →* H₂) (e : (Q₁ × Q₂) ≃ₜ+ Q) (eqv : ∀ γ x y, e (r₁ (f₁ γ) x, r₂ (f₂ γ) y) = r (f γ) (e (x, y))) :
    Pic.comap f D.tw = Pic.comap f₁ D₁.tw * Pic.comap f₂ D₂.tw := by
  obtain ⟨_, _⟩ := D₁.profinite
  let R := Representation.prod (r₁.comp f₁) (r₂.comp f₂)
  let w : Aff R →* Aff r := Aff.map f e.toAddMonoidHom fun γ x => eqv γ x.1 x.2
  let q : Aff R →* Aff (r₁.comp f₁) := Aff.map (.id G) (.fst _ _) fun _ _ => rfl
  let w₂ : Aff R →* Aff r₂ := Aff.map f₂ (.snd _ _) fun _ _ => rfl
  let α := D₁.act.comap (Aff.along r₁ f₁)
  let β := (α.comap q).prod (D₂.act.comap w₂)
  let χ := D₂.χ.comp (f₂.comp (Aff.lin (r₁.comp f₁)))
  have s₂ := D₂.gammaSpaceModel_prod w₂ q (f₂.comp (Aff.lin _)) (fun _ => rfl) α
  have s₁ := (D₁.sp' (Aff.along r₁ f₁) (Aff.lin _) f₁ fun _ => rfl).tws χ
  have s : Sp (bar (β.rep p)) ((line p (D₂.χ.comp f₂ * D₁.χ.comp f₁)).comp (Aff.lin R)) (Pic.comap (Aff.lin R) (Pic.comap f₁ D₁.tw * Pic.comap f₂ D₂.tw)) _ _ :=
    Sp.cast ((s₂.comp (s₁.res q) id fun _ _ => rfl).map (ActsByMeans.line ((D₂.χ.comp f₂ * D₁.χ.comp f₁).comp (Aff.lin R))) .id .id fun _ _ => (mul_assoc _ _ _).symm)
      (by rw [mul_comm, map_mul]; simp only [← Pic.comap_comp]; rfl)
  obtain ⟨c, c1, c2⟩ := D.model w (Aff.lin R) f (fun _ => rfl) s.1 (.aff _ _ _ (D₁.div.prodMap D₂.div) e.surjective.denseRange)
    (Sc.pull e.symm.toHomeomorph) (Sc.pull_bij _) (fun _ => rfl) fun γ a x => Eq.trans (congrArg (β.rep p γ a).1 (e.symm_apply_eq.2 (Eq.symm <|
      (map_add e γ.v (_, _)).trans (congrArg _ ((eqv γ.g _ _).trans (congrArg _ (e.apply_symm_apply x))))))) (β.rep_f γ a (e.symm x))
  refine c1.unique Aff.lin_surj c2 s ?_
  let Φ := (bar (β.rep p)).res (Aff.lin R).ker.subtype
  let Ψ := (bar (tws χ (α.rep p))).res (Aff.lin (r₁.comp f₁)).ker.subtype
  have v : Φ.Valid := (bar_valid _).res _ Subtype.val_injective
  have v' : Ψ.Valid := (bar_valid _).res _ Subtype.val_injective
  let u : (Aff.lin R).ker →* (Aff.lin (r₁.comp f₁)).ker := .mk' (fun x => ⟨q x, x.2⟩) fun _ _ => rfl
  have co : Φ.IsCocycle Ψ u q D₂.g fun s => D₂.ctr (s.map w₂) :=
    ⟨⟨fun _ _ => rfl, fun s l => linOn_of_add (s₂.isCocycle_of_spherical.add s l), fun γ => s₂.isCocycle_of_spherical.nat γ, by intros; trivial, by rintro _ _ _ _ _ _ rfl; exact map_zero _⟩,
      fun _ t _ => s₂.isCocycle_of_spherical.closed t⟩
  have k1 (x : u.ker) : q x = 1 := congrArg Subtype.val x.2
  have bi : Bijective fun x : u.ker => x.1.1.v.2 :=
    ⟨fun x y e => by ext; exacts [congrArg Aff.v ((k1 x).trans (k1 y).symm), e, by simp], fun x => ⟨⟨⟨⟨(0, x), 1⟩, rfl⟩, rfl⟩, rfl⟩⟩
  have qi := co.qis v v' (fun x => ⟨⟨⟨(x.1.v, 0), x.1.g⟩, x.2⟩, rfl⟩) (fun x => ⟨⟨(x.v, 0), x.g⟩, rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) fun _ _ => by
    erw [Submodule.map_top, Submodule.range_mkQ]
    exact (D₂.tr_prod (act := Φ.act) (ρ := (β.rep p).comp (Aff.lin R).ker.subtype) (w := w₂.comp (Aff.lin R).ker.subtype) (Δ := u.ker) v
      ⟨.of D₂.div _ bi fun _ _ => by simp, fun x => by simp [w₂], bi.2.denseRange⟩ w₂ (fun _ => w₂.map_mul _) .id bijective_id fun γ a y x =>
        Eq.trans (congrArg (β.rep p γ a).1 (by simp [β, k1])) (β.rep_f γ a (y, x))).equiv (Submodule.mkQ ⊥)
      (Submodule.quotEquivOfEqBot ⊥ rfl).symm.bijective fun _ _ => rfl
  have t : Tr Ψ _ _ := D₁.tr_one (w := Aff.along r₁ f₁) (bar_valid _) (.aff _ _ _ D₁.div denseRange_id) (Aff.along r₁ f₁) (map_mul _) .id bijective_id
    fun γ a x => (congrArg₂ (· * ·) (by simp [χ]) (α.rep_f γ a x)).trans (one_mul _)
  obtain ⟨y, y1, y2⟩ := t.surj 1 trivial
  obtain ⟨x, z, x1, x2⟩ := qi.surj y y1
  have ic := s.isCocycle_of_spherical.isCo (Aff.lin R).ker.subtype fun _ _ => by simp
  refine (nz_iff ic v).2 ⟨x, x1, ne_zero_of_eq_one ?_⟩
  rw [← y2, ← sub_eq_of_eq_add x2, map_sub, desc_d_eq t.1 v' t.closed, sub_zero, ← LinearMap.comp_apply]
  refine LinearMap.congr_fun (Sys.hom_ext fun l _ a m => ?_) x
  rw [LinearMap.comp_apply, ic.desc_of m, co.1.cap_of v v' m, t.desc_of trivial]
  exact if_congr (by simp; omega) (by simp [cup]) rfl

end Frame
end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
