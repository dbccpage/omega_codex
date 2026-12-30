import Gln.Functoriality.SmallRank.ModuliSpaces.UnitaryShimuraModels.ModuliScheme
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Rigidity
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG.PELLevelCondition
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Hf
export _root_.UnitaryShimuraModels.Hf (bil_congr exists_isBC_id_of_isBC isBaseChange_of_isIso isBaseChange_refl specMap_ringHom_id₅)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i : Lev D}
variable {T T' T'' : Type} [CommRing T] [CommRing T'] [CommRing T''] {σ : T →+* T'} {τ : T' →+* T''}
abbrev cL (u : NaiveModuliObject₃ i T) : Pic u.X.A := cl u.u.pol u.u.pol_isInvertible
def Pn (u : NaiveModuliObject₃ i T) (l : Fin (2 * D.g)) : u.X.Pt (𝟙 _) := u.u.P l
structure IsLevelBaseChange (σ : T →+* T') (u : NaiveModuliObject₃ i T) (u' : NaiveModuliObject₃ i T') (a : u'.X.A ⟶ u.X.A) : Prop where
  bc : IsBC σ u.X u'.X a
  lin : ∀ b, Hom.m (End.h (u'.ι b)) ≫ a = a ≫ Hom.m (End.h (u.ι b))
  cls : ∀ (Z : SmallScheme₄) (v : Z ⟶ Sp T') (t : Z ⟶ Sp T) (e : v ≫ spm σ = t) (y z : u'.X.Pt v),
    bil (cL u') y z = bil (cL u) (Obj.pu bc v t e y) (Obj.pu bc v t e z)
  P : ∀ l, (Pn u' l).1 ≫ a = spm σ ≫ (Pn u l).1
  Q : ∀ s, (u'.Q s).1 ≫ a = spm σ ≫ (u.Q s).1
theorem IsLevelBaseChange.isLevelBaseChange_of_baseChange {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {a} (h : u.IsNaiveObjectBaseChange₃ σ u' a) : IsLevelBaseChange σ u u' a :=
  ⟨h.1, h.2.1, fun _ _ _ e y z => Obj.pairing_baseChange h.1 _ _ (locIso_of_iso _ h.2.2.1) e y z, h.2.2.2.1, h.2.2.2.2⟩
theorem IsLevelBaseChange.of_iso {u u' : NaiveModuliObject₃ i T} (h : u.Iso u') : ∃ a, IsLevelBaseChange (RingHom.id T) u' u a := by
  obtain ⟨θ, _, h1, h2, h3, h4⟩ := h
  exact ⟨Hom.m θ, isBaseChange_of_isIso θ, fun b => congrArg Hom.m (h1 b),
    fun _ _ _ e y z => Obj.pairing_baseChange (isBaseChange_of_isIso θ) _ _ h2 e y z,
    fun l => by rw [specMap_ringHom_id₅, Category.id_comp]; exact h3 l, fun l => by rw [specMap_ringHom_id₅, Category.id_comp, h4]⟩
theorem IsLevelBaseChange.refl (u : NaiveModuliObject₃ i T) : IsLevelBaseChange (RingHom.id T) u u (𝟙 _) :=
  ⟨isBaseChange_refl _, fun b => by simp, fun _ _ _ _ y z => bil_congr _ (Category.comp_id _).symm (Category.comp_id _).symm,
    fun l => by simp [specMap_ringHom_id₅], fun l => by simp [specMap_ringHom_id₅]⟩
theorem IsLevelBaseChange.comp {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {u'' : NaiveModuliObject₃ i T''} {a a'} (h : IsLevelBaseChange σ u u' a) (h' : IsLevelBaseChange τ u' u'' a') :
    IsLevelBaseChange (τ.comp σ) u u'' (a' ≫ a) where
  bc := AbelianSchemeRigidity.IsBC.comp' h.bc h'.bc
  lin b := by rw [reassoc_of% (h'.lin b), h.lin, Category.assoc]
  cls Z v t e y z := by
    rw [h'.cls Z v _ rfl, h.cls Z _ _ rfl]
    exact bil_congr _ (Category.assoc _ _ _) (Category.assoc _ _ _)
  P l := by rw [reassoc_of% (h'.P l), h.P, specMap_comp_eq₁₃, Category.assoc]
  Q l := by rw [reassoc_of% (h'.Q l), h.Q, specMap_comp_eq₁₃, Category.assoc]
theorem IsLevelBaseChange.exists_levelBaseChange_comp_eq {u : NaiveModuliObject₃ i T} {u₁ u₂ : NaiveModuliObject₃ i T'} {a₁ a₂} (h₁ : IsLevelBaseChange σ u u₁ a₁) (h₂ : IsLevelBaseChange σ u u₂ a₂) :
    ∃ a, IsLevelBaseChange (RingHom.id T') u₂ u₁ a ∧ a ≫ a₂ = a₁ := by
  obtain ⟨a, ha, rfl⟩ := exists_isBC_id_of_isBC h₁.bc h₂.bc
  have w : a ≫ u₂.X.f = u₁.X.f := by rw [ha.pb.w, specMap_ringHom_id₅, Category.comp_id]
  refine ⟨a, ⟨ha, fun b => h₂.bc.pb.hom_ext ?_ ?_, fun Z v t e y z => ?_, fun l => h₂.bc.pb.hom_ext ?_ ?_,
    fun l => h₂.bc.pb.hom_ext ?_ ?_⟩, rfl⟩
  · rw [Category.assoc, h₁.lin, Category.assoc, Category.assoc, h₂.lin]
  · rw [Category.assoc, w, Hom.over, Category.assoc, Hom.over, w]
  · rw [h₁.cls Z v _ rfl, h₂.cls Z _ _ rfl]
    exact bil_congr _ (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  · rw [Category.assoc, h₁.P, specMap_ringHom_id₅, Category.id_comp, h₂.P]
  · rw [Category.assoc, w, specMap_ringHom_id₅, Category.id_comp]; exact (Pn u₁ l).2.trans (Pn u₂ l).2.symm
  · rw [Category.assoc, h₁.Q, specMap_ringHom_id₅, Category.id_comp, h₂.Q]
  · rw [Category.assoc, w, specMap_ringHom_id₅, Category.id_comp, (u₁.Q l).2, (u₂.Q l).2]
theorem IsLevelBaseChange.of_pt (ob : ObjectBaseChangeCompatibility) {R : Type} [CommRing R] (S : Mod i R) (s : R →+* T) (u : NaiveModuliObject₃ i T) (u' : NaiveModuliObject₃ i T')
    (h : S.pt (σ.comp s) u' = spm σ ≫ S.pt s u) : ∃ a, IsLevelBaseChange σ u u' a := by
  obtain ⟨v, a, ha⟩ := (ob k D T T' σ).1 i u
  obtain ⟨b, hb⟩ := IsLevelBaseChange.of_iso ((S.pt_iff _ u' v).1 (h.trans (S.pt_bc s σ u v a ha).symm))
  exact ⟨_, (IsLevelBaseChange.isLevelBaseChange_of_baseChange ha).comp hb⟩
section sec
variable {g : ℕ} {X : AbS T g} {X' : AbS T' g} {a : X'.A ⟶ X.A}
end sec
def ExtraTorsionCombination₂ (q : Fin (2 * D.g) → Fin i.r) (u : NaiveModuliObject₃ i T) (c : Fin (2 * D.g) → ℤ) : u.X.Pt (𝟙 _) := ∑ l, c l • u.Q (q l)
theorem IsLevelBaseChange.extraTorsionCombination_comp₂ {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {a} (h : IsLevelBaseChange σ u u' a) (q c) :
    (ExtraTorsionCombination₂ q u' c).1 ≫ a = spm σ ≫ (ExtraTorsionCombination₂ q u c).1 := by
  have : Obj.pu h.bc (𝟙 _) (spm σ) (Category.id_comp _) (PELLevelCondition.ExtraTorsionCombination₂ q u' c) =
      Pt.res u.X (spm σ) (Category.comp_id _) (PELLevelCondition.ExtraTorsionCombination₂ q u c) := by
    simp only [PELLevelCondition.ExtraTorsionCombination₂, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun l _ => congrArg _ (Subtype.ext (h.Q _))
  exact congrArg Subtype.val this
theorem Qc_tors (q) (u : NaiveModuliObject₃ i T) (c) : i.m • ExtraTorsionCombination₂ q u c = 0 := by
  rw [ExtraTorsionCombination₂, Finset.smul_sum]
  exact Finset.sum_eq_zero fun l _ => by rw [smul_comm, u.Q_tors, smul_zero]
def Full (q : Fin (2 * D.g) → Fin i.r) (M : ℕ) (u : NaiveModuliObject₃ i T) : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F] (w : Sp F ⟶ Sp T) (x : u.X.Pt w), M • x = 0 → ∃ c, x.1 = w ≫ (ExtraTorsionCombination₂ q u c).1
theorem Full.down {q M} {u : NaiveModuliObject₃ i T} {u' : NaiveModuliObject₃ i T'} {a} (h : IsLevelBaseChange σ u u' a) (H : Full q M u) : Full q M u' := by
  intro F _ _ w x hx
  obtain ⟨c, hc⟩ := H F _ (Obj.pu h.bc w _ rfl x) (by rw [← map_nsmul, hx, map_zero])
  refine ⟨c, h.bc.pb.hom_ext ?_ ?_⟩
  · rw [Category.assoc, h.extraTorsionCombination_comp₂, ← Category.assoc]; exact hc
  · rw [x.2, Category.assoc, (ExtraTorsionCombination₂ q u' c).2, Category.comp_id]
end SG.PELLevelCondition

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG.PELLevelCondition
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Hf
export _root_.UnitaryShimuraModels.Hf (QI dense_of_inj exists_homScheme hom_ext_fam nrm_hom pushPoint_app exists_QI_of_baseChange isQuasiInverse_iff sec_uniq sec_up sec_zero specMap_ringHom_id₅ tors_open tors_zero)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D}
variable {T T' : Type} [CommRing T] [CommRing T'] {σ : T →+* T'}
structure Par (i j : Lev D) where
  q : Fin (2 * D.g) → Fin i.r
  Y : (Fin (2 * D.g) → ℤ) → D.V
  M : ℕ
  n₁ : ℕ
  n₂ : ℕ
  hM : 0 < M
  h₂ : 0 < n₂
  hP : ∀ l, ∃ c, Y c - (j.n : ℚ)⁻¹ • D.e l ∈ D.Λ
  hQ : ∀ s, ∃ c, Y c - j.x s ∈ D.Λ
structure Cond (p : Par i j) (u : NaiveModuliObject₃ i T) (v : NaiveModuliObject₃ j T) (Φ : Hom u.X v.X) : Prop where
  lin : IsOrderLinearHom u.ι v.ι Φ
  cls : ∀ (Z : SmallScheme₄) (t : Z ⟶ Sp T) (x y : u.X.Pt t),
    p.n₂ • bil (cL v) (Hom.app Φ t x) (Hom.app Φ t y) = p.n₁ • bil (cL u) x y
  P : ∀ c l, p.Y c - (j.n : ℚ)⁻¹ • D.e l ∈ D.Λ → Hom.app Φ _ (ExtraTorsionCombination₂ p.q u c) = Pn v l
  Q : ∀ c s, p.Y c - j.x s ∈ D.Λ → Hom.app Φ _ (ExtraTorsionCombination₂ p.q u c) = v.Q s
  k0 : ∀ c, p.Y c ∈ D.Λ → Hom.app Φ _ (ExtraTorsionCombination₂ p.q u c) = 0
  k1 : ∀ c, p.Y c ∉ D.Λ → ∀ (Z : SmallScheme₄) (w : Z ⟶ Sp T),
    w ≫ (Hom.app Φ _ (ExtraTorsionCombination₂ p.q u c)).1 = w ≫ (0 : v.X.Pt (𝟙 _)).1 → IsEmpty Z
  qi : ∃ Ψ, QI p.M Φ Ψ
variable {p : Par i j}
theorem sec_app {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ i T'} {v' : NaiveModuliObject₃ j T'} {a b} (h : IsLevelBaseChange σ u u' a)
    {Φ : Hom u.X v.X} {Φ' : Hom u'.X v'.X} (e : Hom.m Φ' ≫ b = a ≫ Hom.m Φ) (c) :
    (Hom.app Φ' _ (ExtraTorsionCombination₂ p.q u' c)).1 ≫ b = spm σ ≫ (Hom.app Φ _ (ExtraTorsionCombination₂ p.q u c)).1 := by
  rw [Hom.app_val, Hom.app_val, Category.assoc, e, reassoc_of% (h.extraTorsionCombination_comp₂ p.q c)]
theorem Cond.down (bcH : HomBaseChange) {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ j T} {u' : NaiveModuliObject₃ i T'} {v' : NaiveModuliObject₃ j T'} {a b}
    (h : IsLevelBaseChange σ u u' a) (h' : IsLevelBaseChange σ v v' b) {Φ : Hom u.X v.X} {Φ' : Hom u'.X v'.X}
    (e : Hom.m Φ' ≫ b = a ≫ Hom.m Φ) (H : Cond p u v Φ) : Cond p u' v' Φ' where
  lin c := Hom.ext' (h'.bc.pb.hom_ext (by
    have := congrArg Hom.m (H.lin c)
    simp only [Hom.comp_m, Category.assoc] at this ⊢
    rw [e, reassoc_of% (h.lin c), this, h'.lin, reassoc_of% e])
    (by rw [Hom.over, Hom.over]))
  cls Z t x y := by
    rw [h'.cls Z t _ rfl, h.cls Z t _ rfl, pushPoint_app h.bc h'.bc e, pushPoint_app h.bc h'.bc e, H.cls]
  P c l hc := sec_uniq h'.bc (sec_app h e c) (by rw [H.P c l hc]; exact h'.P l)
  Q c l hc := sec_uniq h'.bc (sec_app h e c) (by rw [H.Q c l hc]; exact h'.Q l)
  k0 c hc := sec_uniq h'.bc (sec_app h e c) (by rw [H.k0 c hc]; exact sec_zero h'.bc)
  k1 c hc Z w hw := H.k1 c hc Z (w ≫ spm σ) (by
    rw [Category.assoc, Category.assoc, ← sec_app h e c, ← sec_zero h'.bc, reassoc_of% hw])
  qi := by
    obtain ⟨Ψ, hΨ⟩ := H.qi
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ h'.bc h.bc
    exact ⟨β Ψ, hΨ.down h.bc h'.bc e (hβ Ψ).1⟩
theorem Cond.up (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) [IsNoetherianRing T]
    (hu : IsUnit (i.m : T)) {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ j T} (Φ : Hom u.X v.X) (ι : Type) [Finite ι] (Ω : ι → Type)
    [∀ c, Field (Ω c)] (φ : ∀ c, T →+* Ω c) (hφ : ∀ t, (∀ c, φ c t = 0) → t = 0)
    (H : ∀ c, ∃ (u' : NaiveModuliObject₃ i (Ω c)) (v' : NaiveModuliObject₃ j (Ω c)) (a : _) (b : _) (Φ' : Hom u'.X v'.X), IsLevelBaseChange (φ c) u u' a ∧
      IsLevelBaseChange (φ c) v v' b ∧ Hom.m Φ' ≫ b = a ≫ Hom.m Φ ∧ Cond p u' v' Φ') : Cond p u v Φ := by
  choose u' v' a b Φ' h h' e H using H
  refine ⟨fun β => hom_ext_fam Ω φ hφ fun c Z t x => ?_, ?_, fun c l hc => sec_up Ω φ hφ fun d => ?_,
    fun c l hc => sec_up Ω φ hφ fun d => ?_, fun c hc => sec_up Ω φ hφ fun d => ?_, fun c hc Z w hw => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Obj.exists_pu_eq (h c).bc t _ rfl x
    rw [Hom.comp_app, Hom.comp_app, ← pushPoint_app (h c).bc (h c).bc ((h c).lin β), ← pushPoint_app (h c).bc (h' c).bc (e c),
      ← pushPoint_app (h c).bc (h' c).bc (e c), ← pushPoint_app (h' c).bc (h' c).bc ((h' c).lin β), ← Hom.comp_app,
      (H c).lin, Hom.comp_app]
  · obtain ⟨I, hI⟩ := exists_ideal (isBirigidified_mumford (p.n₂ • pbc (Hom.m Φ) (cL v) - p.n₁ • cL u))
    have h0 : I ≤ RingHom.ker (RingHom.id T) := fun t ht => hφ t fun c => (hI _ (φ c)).1 (by
      intro Z t t' et x y
      obtain ⟨x, rfl⟩ := Obj.exists_pu_eq (h c).bc t' _ et x
      obtain ⟨y, rfl⟩ := Obj.exists_pu_eq (h c).bc t' _ et y
      rw [picPullback_pair_mum_eq_bil, bil_sub, bil_nsmul, bil_nsmul, bil_picPullback_eq_bil_app, ← pushPoint_app (h c).bc (h' c).bc (e c),
        ← pushPoint_app (h c).bc (h' c).bc (e c), ← (h c).cls, ← (h' c).cls, (H c).cls, sub_self]) ht
    intro Z t x y
    have := (hI _ _).2 h0 Z t t (by rw [specMap_ringHom_id₅, Category.comp_id]) x y
    rwa [picPullback_pair_mum_eq_bil, bil_sub, bil_nsmul, bil_nsmul, bil_picPullback_eq_bil_app, sub_eq_zero] at this
  · rw [← sec_app (h d) (e d), (H d).P c l hc]; exact (h' d).P l
  · rw [← sec_app (h d) (e d), (H d).Q c l hc]; exact (h' d).Q l
  · rw [← sec_app (h d) (e d), (H d).k0 c hc]; exact sec_zero (h' d).bc
  · obtain ⟨O, hO⟩ := tors_open v.X i.m i.hm hu (Hom.app Φ _ (ExtraTorsionCombination₂ p.q u c)) (by rw [← map_nsmul, Qc_tors, map_zero])
    refine ⟨fun z => ?_⟩
    obtain ⟨y, hy, hy'⟩ := (dense_of_inj Ω φ hφ).inter_open_nonempty _ O.2 ⟨_, (hO Z w).1 hw ⟨z, rfl⟩⟩
    obtain ⟨d, r, rfl⟩ := Set.mem_iUnion.1 hy'
    have := (hO _ (spm (φ d))).2 (by rintro _ ⟨r', rfl⟩; rwa [Subsingleton.elim r' r])
    refine ((H d).k1 c hc _ (𝟙 _) ?_).elim r
    rw [sec_uniq (h' d).bc (sec_app (h d) (e d) c) ((sec_zero (h' d).bc).trans this.symm)]
  · obtain ⟨hs⟩ := exists_homScheme v.X u.X _ v.u.pol_isInvertible v.u.pol_veryAmple _ u.u.pol_isInvertible
      u.u.pol_veryAmple
    refine exists_QI_of_baseChange bcE bcH isog fac Φ hs p.M p.hM ι Ω φ hφ fun c => ?_
    obtain ⟨Ψ, hΨ⟩ := (H c).qi
    exact ⟨_, _, _, _, Φ' c, Ψ, (h c).bc, (h' c).bc, e c, hΨ⟩
theorem Cond.ker (hu : IsUnit (p.M : T)) {u : NaiveModuliObject₃ i T} {v w : NaiveModuliObject₃ j T} {Φ : Hom u.X v.X} {Φ' : Hom u.X w.X}
    (hF : Full p.q p.M u) (H : Cond p u v Φ) (H' : Cond p u w Φ') {Z : SmallScheme₄} (t : Z ⟶ Sp T) (x : u.X.Pt t)
    (hx : Hom.app Φ t x = 0) : Hom.app Φ' t x = 0 := by
  obtain ⟨Ψ, hΨ⟩ := H.qi
  have hM : p.M • x = 0 := by rw [← hΨ, hx, map_zero]
  refine tors_zero w.X p.M p.hM hu _ (by rw [← map_nsmul, hM, map_zero]) fun F _ _ r => ?_
  obtain ⟨c, hc⟩ := hF F _ (Pt.res u.X r rfl x) (by rw [← map_nsmul, hM, map_zero])
  have e : Pt.res u.X r rfl x = Pt.res u.X (r ≫ t) (Category.comp_id _) (ExtraTorsionCombination₂ p.q u c) := Subtype.ext hc
  by_cases h : p.Y c ∈ D.Λ
  · rw [← Hom.app_res, e, Hom.app_res, H'.k0 c h, map_zero]
  · refine (H.k1 c h _ (r ≫ t) ?_).elim (IsLocalRing.closedPoint F)
    have : Pt.res v.X (r ≫ t) (Category.comp_id _) (Hom.app Φ _ (ExtraTorsionCombination₂ p.q u c)) =
        Pt.res v.X (r ≫ t) (Category.comp_id _) 0 := by
      rw [← Hom.app_res, ← e, Hom.app_res, hx, map_zero, map_zero]
    exact congrArg Subtype.val this
theorem Cond.iso (bcE : AbelianSchemeBaseChangeExists) (isog : IsogOf) (fac : Factor) [IsNoetherianRing T] (hu : IsUnit (p.M : T))
    {u : NaiveModuliObject₃ i T} {v w : NaiveModuliObject₃ j T} {Φ : Hom u.X v.X} {Φ' : Hom u.X w.X}
    (hF : Full p.q p.M u) (H : Cond p u v Φ) (H' : Cond p u w Φ') :
    ∃ θ : Hom v.X w.X, Hom.comp θ Φ = Φ' ∧ IsIso (Hom.m θ) ∧ IsOrderLinearHom v.ι w.ι θ ∧
      LocallyIsomorphicOnBase v.X (pb (Hom.m θ) w.u.pol) v.u.pol ∧ (∀ l, (Pn v l).1 ≫ Hom.m θ = (Pn w l).1) ∧
      ∀ s, (v.Q s).1 ≫ Hom.m θ = (w.Q s).1 := by
  obtain ⟨Ψ, hΨ⟩ := H.qi
  obtain ⟨Ψ', hΨ'⟩ := H'.qi
  obtain ⟨i1, i2⟩ := isog T _ _ _ _ _ _ p.hM (isQuasiInverse_iff.1 hΨ)
  obtain ⟨i3, -⟩ := isog T _ _ _ _ _ _ p.hM (isQuasiInverse_iff.1 hΨ')
  have epi : ∀ {Y Z : AbS T D.g} {f : Hom u.X Y} (_ : IsIsog f) {a b : Hom Y Z},
      Hom.m f ≫ Hom.m a = Hom.m f ≫ Hom.m b → a = b := fun {Y Z f} hf {a b} e =>
    (fac T _ _ _ _ _ _ f (Hom.comp a f) hf fun _ _ _ x hx => by rw [Hom.comp_app, hx, map_zero]).unique rfl
      (Hom.ext' e.symm)
  obtain ⟨θ, hθ, -⟩ := fac T _ _ _ _ _ _ Φ Φ' i1 fun _ _ _ x hx => H.ker hu hF H' _ x hx
  obtain ⟨θ', hθ', -⟩ := fac T _ _ _ _ _ _ Φ' Φ i3 fun _ _ _ x hx => H'.ker hu hF H _ x hx
  have e : Hom.m Φ ≫ Hom.m θ = Hom.m Φ' := congrArg Hom.m hθ
  have e' : Hom.m Φ' ≫ Hom.m θ' = Hom.m Φ := congrArg Hom.m hθ'
  haveI : IsIso (Hom.m θ) := ⟨Hom.m θ',
    congrArg Hom.m (epi i1 (a := Hom.comp θ' θ) (b := Hom.id _) (by
      rw [Hom.comp_m, reassoc_of% e, e']; exact (Category.comp_id _).symm)),
    congrArg Hom.m (epi i3 (a := Hom.comp θ θ') (b := Hom.id _) (by
      rw [Hom.comp_m, reassoc_of% e', e]; exact (Category.comp_id _).symm))⟩
  have hl : IsOrderLinearHom v.ι w.ι θ := fun b => epi i1 (by
    have h1 := congrArg Hom.m (H.lin b)
    have h2 := congrArg Hom.m (H'.lin b)
    simp only [Hom.comp_m] at h1 h2 ⊢
    rw [← reassoc_of% h1, e, h2, reassoc_of% e])
  refine ⟨θ, hθ, inferInstance, hl, ?_, fun l => ?_, fun s => ?_⟩
  · have hv := v.u.pol_isInvertible
    have hw := w.u.pol_isInvertible
    have hN : 0 < p.n₂ * p.M * p.M := Nat.mul_pos (Nat.mul_pos p.h₂ p.hM) p.hM
    refine ((rosatiCalculus_of_clCalc (clCalc_of_bcEx bcE) T _ v.X D.O v.ι).2.2.2.2 D.a D.t₀ D.a.2 D.odd D.a_tr).1 _ _ (invertible_pullback _ hw) hv
      ?_ (nrm_hom θ hl _ hw w.nrm) v.nrm
    refine ((clCalc_of_bcEx bcE T _ _ v.X v.X).2.2.2.1 _ _ _ (invertible_pullback _ hw) hv hN).1 ?_
    refine (HeckeRelationCalculus.sameCl_tensorPower_pullback_iff θ hw hv _ _).2 ?_
    intro Z t x y
    have h1 := H.cls Z t (Hom.app Ψ t x) (Hom.app Ψ t y)
    have h2 := H'.cls Z t (Hom.app Ψ t x) (Hom.app Ψ t y)
    have h3 := isQuasiInverse_iff.2 i2 Z t
    rw [← hθ, Hom.comp_app, Hom.comp_app, ← h1] at h2
    simpa only [h3, map_nsmul, bil_nsmul_left, bil_nsmul_right, mul_smul] using h2
  · obtain ⟨c, hc⟩ := p.hP l
    rw [← H.P c l hc, ← H'.P c l hc, Hom.app_val, Hom.app_val, Category.assoc, e]
  · obtain ⟨c, hc⟩ := p.hQ s
    rw [← H.Q c s hc, ← H'.Q c s hc, Hom.app_val, Hom.app_val, Category.assoc, e]
theorem Cond.uniq (bcE : AbelianSchemeBaseChangeExists) (isog : IsogOf) (fac : Factor) [IsNoetherianRing T] (hu : IsUnit (p.M : T))
    (hn : IsUnit (j.n : T)) {u : NaiveModuliObject₃ i T} {v : NaiveModuliObject₃ j T} {Φ Φ' : Hom u.X v.X}
    (hF : Full p.q p.M u) (H : Cond p u v Φ) (H' : Cond p u v Φ') : Φ = Φ' := by
  obtain ⟨θ, rfl, _, -, h2, h3, -⟩ := H.iso bcE isog fac hu hF H'
  let e : v.X.A ≅ v.X.A := asIso (Hom.m θ)
  have ad : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp T) (x y : v.X.Pt t), _ :=
    fun t x y => congrArg Subtype.val (map_add (Hom.app θ t) x y)
  have := PolarisedAbelianScheme.iso_hom_eq_id_of_three_le j.hn hn v.u e (Hom.over θ) ad h3 h2
  exact Hom.ext' (by rw [Hom.comp_m, show Hom.m θ = 𝟙 _ from this, Category.comp_id])
end SG.PELLevelCondition

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG.PELLevelCondition
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Hf
export _root_.UnitaryShimuraModels.Hf (bilinear_app_of_locallyIso ex_inv exists_homScheme hom_desc isQuasiInverse_iff specMap_algebraMap_eq_id tors_open)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D}
theorem cond_desc (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChangeCompatibility) (p : Par i j) {T : Type}
    [CommRing T] [IsNoetherianRing T] (hu : ∀ n : ℕ, 0 < n → IsUnit (n : T)) (u : NaiveModuliObject₃ i T) (v : NaiveModuliObject₃ j T)
    (hF : Full p.q p.M u) (ι : Type) [Finite ι] (Ω : ι → Type)
    [∀ c, Field (Ω c)] (φ : ∀ c, T →+* Ω c) (hφ : ∀ t, (∀ c, φ c t = 0) → t = 0)
    (H : ∀ c, ∃ (u' : NaiveModuliObject₃ i (Ω c)) (v' : NaiveModuliObject₃ j (Ω c)) (a : _) (b : _) (Φ' : Hom u'.X v'.X), IsLevelBaseChange (φ c) u u' a ∧
      IsLevelBaseChange (φ c) v v' b ∧ Cond p u' v' Φ') : ∃ Φ, Cond p u v Φ := by
  obtain ⟨hs⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  have un : ∀ {T T' : Type} [CommRing T] [CommRing T'] (σ : T →+* T'), (∀ n : ℕ, 0 < n → IsUnit (n : T)) →
      ∀ n : ℕ, 0 < n → IsUnit (n : T') := fun σ h n hn => by simpa using (h n hn).map σ
  refine hom_desc bcE bcH
    (fun T _ => {o : NaiveModuliObject₃ i T × NaiveModuliObject₃ j T // (∀ n : ℕ, 0 < n → IsUnit (n : T)) ∧ Full p.q p.M o.1})
    (fun o => o.1.1.X) (fun o => o.1.2.X) (fun σ o o' a b => IsLevelBaseChange σ o.1.1 o'.1.1 a ∧ IsLevelBaseChange σ o.1.2 o'.1.2 b)
    (fun h => ⟨h.1.bc, h.2.bc⟩) ?_ (fun o => ⟨.refl _, .refl _⟩) (fun h h' => ⟨h.1.comp h'.1, h.2.comp h'.2⟩) ?_
    (fun o Φ => Cond p o.1.1 o.1.2 Φ) (fun B e C => C.down bcH B.1 B.2 e) ?_ ?_ ⟨(u, v), hu, hF⟩ hs ι Ω φ hφ ?_
  · intro T T' _ _ σ o
    obtain ⟨u', a, ha⟩ := (ob k D T T' σ).1 i o.1.1
    obtain ⟨v', b, hb⟩ := (ob k D T T' σ).1 j o.1.2
    exact ⟨⟨(u', v'), un σ o.2.1, o.2.2.down (.isLevelBaseChange_of_baseChange ha)⟩, a, b, .isLevelBaseChange_of_baseChange ha, .isLevelBaseChange_of_baseChange hb⟩
  · intro T T' _ _ σ o o₁ o₂ a₁ b₁ a₂ b₂ h₁ h₂
    obtain ⟨a, ha, ea⟩ := h₁.1.exists_levelBaseChange_comp_eq h₂.1
    obtain ⟨b, hb, eb⟩ := h₁.2.exists_levelBaseChange_comp_eq h₂.2
    exact ⟨a, b, ⟨ha, hb⟩, ea, eb⟩
  · intro T _ _ o Φ Φ' h h'
    exact h.uniq bcE isog fac (o.2.1 _ p.hM) (o.2.1 _ (by have := j.hn; omega)) o.2.2 h'
  · intro T _ _ o Φ ι _ Ω _ φ hφ H
    refine Cond.up bcE bcH isog fac (o.2.1 _ i.hm) Φ ι Ω φ hφ fun c => ?_
    obtain ⟨o', a, b, Φ', h, e, C⟩ := H c
    exact ⟨_, _, a, b, Φ', h.1, h.2, e, C⟩
  · intro c
    obtain ⟨u', v', a, b, Φ', h, h', C⟩ := H c
    exact ⟨⟨(u', v'), un (φ c) hu, hF.down h⟩, a, b, Φ', ⟨h, h'⟩, C⟩

def yv (D : Dat k) (M : ℕ) (c : Fin (2 * D.g) → ℤ) : D.V := ∑ l, c l • (M : ℚ)⁻¹ • D.e l
theorem nsmul_inv (m : ℕ) (hm : 0 < m) (y : D.V) : m • ((m : ℚ)⁻¹ • y) = y := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hm.ne'), one_smul]
theorem g_nsmul (δ : D.G) (m : ℕ) (y : D.V) : δ • (m • y) = m • δ • y :=
  (DistribMulAction.toAddMonoidHom D.V δ).map_nsmul m y
theorem exists_sub_mem_lattice_of_nsmul_mem₂ {M : ℕ} (hM : 0 < M) {y : D.V} (h : M • y ∈ D.Λ) : ∃ c, y - yv D M c ∈ D.Λ := by
  obtain ⟨c, z, hz, e⟩ := D.e_span M _ hM h
  refine ⟨c, ?_⟩
  have h0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have : y - yv D M c = z := by
    apply smul_right_injective D.V h0
    simp only [smul_sub, yv, Finset.smul_sum, Nat.cast_smul_eq_nsmul, e]
    rw [sub_eq_iff_eq_add']
    congr 1
    exact Finset.sum_congr rfl fun l _ => by rw [smul_comm, nsmul_inv M hM]
  rwa [this]
theorem ex_c {δ : D.G} {m n₀ N M : ℕ} (hm : 0 < m) (hM : 0 < M) (h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ)
    (h2 : ∀ y ∈ D.Λ, n₀ • δ • y ∈ D.Λ) (hd : n₀ * (N * m) ∣ M) {z : D.V} (hz : N • z ∈ D.Λ) :
    ∃ c, m • δ⁻¹ • yv D M c - z ∈ D.Λ := by
  obtain ⟨c, hc⟩ := exists_sub_mem_lattice_of_nsmul_mem₂ hM (y := δ • (m : ℚ)⁻¹ • z) (by
    obtain ⟨r, rfl⟩ := hd
    rw [mul_comm, mul_smul, mul_smul, ← g_nsmul δ (N * m), mul_smul, nsmul_inv m hm]
    exact nsmul_mem (h2 _ hz) _)
  refine ⟨c, ?_⟩
  have := D.Λ.neg_mem (h1 _ hc)
  rwa [smul_sub, smul_sub, inv_smul_smul, nsmul_inv m hm, neg_sub] at this
variable {Ω : Type} [Field Ω] {M : ℕ} {hM : 0 < M}
theorem eta_Qc (u : NaiveModuliObject₃ (i.full M hM) Ω) (f : D.V →+ u.X.P Ω)
    (h : ∀ r, (f ((i.full M hM).x r)).1 = spm (algebraMap Ω Ω) ≫ (u.Q r).1) (c) :
    (f (yv D M c)).1 = (ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u c).1 := by
  have : f (yv D M c) = Pt.res u.X (spm (algebraMap Ω Ω)) (Category.comp_id _)
      (ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u c) := by
    simp only [yv, ExtraTorsionCombination₂, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun l _ => congrArg _ (Subtype.ext ?_)
    rw [Pt.res_val, ← h]
    congr 2
    exact (Fin.append_right i.x (fun j => (M : ℚ)⁻¹ • D.e j) l).symm
  rw [this, Pt.res_val, specMap_algebraMap_eq_id, Category.id_comp]
theorem cond_of_rel (isog : IsogOf) (fac : Factor) (rc : RelCalc) [IsAlgClosed Ω] [CharZero Ω] {s : 𝓞 k →+* Ω}
    {δ : D.G} {m c₁ c₂ : ℕ} {c : ℚ} (hm : 0 < m) (h1 : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) (hc : D.Sim δ c) (hc0 : 0 < c)
    (hc₂ : 0 < c₂) (he : (c₁ : ℚ) * c = m ^ 2 * c₂) (hd : c₁ ∣ M) (P : Par (i.full M hM) j)
    (e1 : P.q = Fin.natAdd i.r) (e2 : ∀ c, P.Y c = m • δ⁻¹ • yv D M c) (e3 : P.M = M) (e4 : P.n₁ = c₁ * j.t)
    (e5 : P.n₂ = c₂ * i.t) {p p' : InfiniteLevelPoint₃ D s} {u : NaiveModuliObject₃ (i.full M hM) Ω} {v : NaiveModuliObject₃ j Ω} (hr : Rel δ p p')
    (hu : IsImageAtLevel₃ _ p u) (hv : IsImageAtLevel₃ j p' v) : ∃ Φ, Cond P u v Φ := by
  obtain ⟨φ, f1, ⟨ψ, n, hn, f2⟩, f3, f4⟩ := (rc k D Ω s).2.2.2.2.1 δ p p' m hr hm h1
  have f5 := f4 c c₁ c₂ hc hc0 hc₂ he
  obtain ⟨θ, _, a1, a2, -, a4⟩ := hu
  obtain ⟨θ', _, b1, b2, b3, b4⟩ := hv
  obtain ⟨χ, hχ⟩ := ex_inv fac θ
  obtain ⟨χ', hχ'⟩ := ex_inv fac θ'
  have k1 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app θ t (Hom.app χ t x) = x := fun t x => Subtype.ext (by simp [hχ])
  have k2 : ∀ {Z : SmallScheme₄} (t : Z ⟶ Sp Ω) x, Hom.app χ' t (Hom.app θ' t x) = x := fun t x => Subtype.ext (by simp [hχ'])
  have key : ∀ c, (Hom.app (Hom.comp θ' (Hom.comp φ χ)) _ (ExtraTorsionCombination₂ P.q u c)).1 = (p'.μ.η (P.Y c)).1 ≫ Hom.m θ' := by
    intro c
    have := eta_Qc u ((Hom.app θ _).comp p.μ.η) a4 c
    rw [e2, ← f3, smul_inv_smul, Hom.app_val, e1, ← this]
    simp [hχ]
  have eq : ∀ {y z}, y - z ∈ D.Λ → p'.μ.η y = p'.μ.η z := fun h => by rwa [← sub_eq_zero, ← map_sub, p'.μ.ker]
  have z0 : (0 : p'.X.P Ω).1 ≫ Hom.m θ' = (0 : v.X.Pt (𝟙 _)).1 := by
    rw [← Hom.app_val, map_zero, zero_val, zero_val, specMap_algebraMap_eq_id]
  refine ⟨Hom.comp θ' (Hom.comp φ χ), HeckeRelationCalculus.oLinear_comp (HeckeRelationCalculus.oLinear_comp (fun b => Hom.ext' ?_) f1) b1,
    fun Z t x y => ?_, fun c l h => Subtype.ext ?_, fun c l h => Subtype.ext ?_, fun c h => Subtype.ext ?_,
    fun c h Z w hw => ⟨fun z => h ?_⟩, ?_⟩
  · have := congrArg Hom.m (a1 b)
    simp only [Hom.comp_m, hχ] at this ⊢
    rw [IsIso.comp_inv_eq, Category.assoc, this, IsIso.inv_hom_id_assoc]
  · have := (HeckeRelationCalculus.sameCl_tensorPower_pullback_iff φ p'.inv p.inv _ _).1 f5 Z t (Hom.app χ t x) (Hom.app χ t y)
    have h2 := bilinear_app_of_locallyIso θ p.inv u.u.pol_isInvertible a2 t (Hom.app χ t x) (Hom.app χ t y)
    rw [k1, k1] at h2
    rw [Hom.comp_app, Hom.comp_app, Hom.comp_app, Hom.comp_app, bilinear_app_of_locallyIso θ' p'.inv _ b2, h2, e4, e5, smul_smul,
      mul_assoc, mul_comm, mul_smul, this, smul_smul, smul_smul]
    congr 1
    change i.t * j.t * c₁ = c₁ * j.t * i.t
    ring
  · rw [key, eq h, b3, specMap_algebraMap_eq_id]; exact Category.id_comp _
  · rw [key, eq h, b4, specMap_algebraMap_eq_id, Category.id_comp]
  · rw [key, (p'.μ.ker _).2 h, z0]
  · obtain ⟨O, hO⟩ := tors_open v.X _ (i.full M hM).hm (Nat.cast_ne_zero.2 (i.full M hM).hm.ne').isUnit
      (Hom.app (Hom.comp θ' (Hom.comp φ χ)) _ (ExtraTorsionCombination₂ P.q u c)) (by rw [← map_nsmul, Qc_tors, map_zero])
    have := (hO _ (𝟙 _)).2 fun r _ => by rw [Subsingleton.elim r (w z)]; exact (hO Z w).1 hw ⟨z, rfl⟩
    rw [Category.id_comp, Category.id_comp, key, ← z0, cancel_mono] at this
    exact (p'.μ.ker _).1 (Subtype.ext this)
  · obtain ⟨ρ, hρ, -⟩ := fac Ω _ _ _ _ _ _ φ (M • Hom.id p.X) (isog Ω _ _ _ φ ψ n hn f2).1 fun T _ _ x hx => by
      obtain ⟨r, rfl⟩ := hd
      have := HeckeRelationCalculus.ker_of_sameCl φ p.inv p'.inv 1 c₁ c₂ p.ker f5 T x hx
      rw [one_mul] at this
      rw [app_nsmul_id, mul_comm, mul_smul, this, smul_zero]
    refine ⟨Hom.comp θ (Hom.comp ρ χ'), fun Z t x => ?_⟩
    simp only [Hom.comp_app]
    rw [k2, isQuasiInverse_iff.2 hρ, map_nsmul, k1, e3]
theorem full_of_adm {s : 𝓞 k →+* Ω} {u : NaiveModuliObject₃ (i.full M hM) Ω} (h : u.Adm s) (x : u.X.P Ω) (hx : M • x = 0) :
    ∃ c, x.1 = (ExtraTorsionCombination₂ (i := i.full M hM) (Fin.natAdd i.r) u c).1 := by
  obtain ⟨-, μ, -, h2⟩ := h
  obtain ⟨y, rfl⟩ := μ.surj x M hM hx
  obtain ⟨c, hc⟩ := exists_sub_mem_lattice_of_nsmul_mem₂ hM ((μ.ker _).1 (by rw [map_nsmul, hx]))
  rw [← μ.ker, map_sub, sub_eq_zero] at hc
  exact ⟨c, by rw [hc, eta_Qc u μ.η h2]⟩
end SG.PELLevelCondition

end
end
section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian NumberField
noncomputable section
namespace SG.PELLevelCondition
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.Hf
export _root_.UnitaryShimuraModels.Hf (cz ex_geom exists_ringHom_spm_eq sect specMap_algebraMap_eq_id specMap_injective₇)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {i j : Lev D}
theorem full_of_sh (ob : ObjectBaseChangeCompatibility) {M : ℕ} {hM : 0 < M} {K : Type} [Field K] [CharZero K] {s₀ : 𝓞 k →+* K}
    (S : Sh (i.full M hM) s₀) {T : Type} [CommRing T] (s : K →+* T) (u : NaiveModuliObject₃ (i.full M hM) T) (x : Sp T ⟶ S.X)
    (h : x ≫ S.c = S.pt s u) : Full (i := i.full M hM) (Fin.natAdd i.r) M u := by
  intro F _ _ w y hy
  obtain ⟨φ, rfl⟩ := exists_ringHom_spm_eq w
  haveI := cz (φ.comp s)
  obtain ⟨u', a, ha⟩ := (ob k D T F φ).1 _ u
  have hA := (S.adm (φ.comp s) u' (φ.comp s).injective).1
    ⟨spm φ ≫ x, by rw [Category.assoc, h, S.pt_bc s φ u u' a ha]⟩
  have e : spm (algebraMap F F) ≫ spm φ = spm φ := by rw [specMap_algebraMap_eq_id, Category.id_comp]
  obtain ⟨y', rfl⟩ := Obj.exists_pu_eq ha.1 _ _ e y
  obtain ⟨c, hc⟩ := full_of_adm hA y' (Obj.pushforwardPoint_injective ha.1 _ _ e (by rw [map_nsmul, hy, map_zero]))
  exact ⟨c, by rw [Obj.pushforwardPoint_val, hc, (IsLevelBaseChange.isLevelBaseChange_of_baseChange ha).extraTorsionCombination_comp₂]⟩
end SG.PELLevelCondition
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS AbelianSchemeBaseChangeExists HomBaseChange Factor IsogOf Sp spm)
open _root_.MiddleDegreeVanishing.SG.PELLevelCondition
open _root_.UnitaryShimuraModels.Hf hiding Cond Full IsLocalBaseChange Par Pn ExtraTorsionCombination Qc_tors cL cond_desc cond_of_rel eta_Qc ex_c full_of_adm full_of_sh g_nsmul nsmul_inv sec_app yv exists_sub_mem_lattice_of_nsmul_mem
open AbS Cl
theorem heckeFull_of_levelStructureCalculus (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChangeCompatibility) (rc : RelCalc)
    (act : Act) (ent : Entry) (lv : LevelStructureCalculus) : HeckeFull := by
  intro k _ _ D i j δ
  obtain ⟨m, hm, h1⟩ := D.G_commensurable δ⁻¹
  obtain ⟨n₀, hn₀, h2⟩ := D.G_commensurable δ
  obtain ⟨c, uc, hc0, hc⟩ := D.G_sim δ
  have hjn : 0 < j.n := by have := j.hn; omega
  have hc₂ : 0 < c.num.natAbs := Int.natAbs_pos.2 (Rat.num_ne_zero.2 hc0.ne')
  have he : ((m ^ 2 * c.den : ℕ) : ℚ) * c = m ^ 2 * (c.num.natAbs : ℕ) := by
    rw [Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0), ← Rat.mul_den_eq_num]; push_cast; ring
  refine ⟨m ^ 2 * c.den * (n₀ * (j.n * j.m * m)), by have := c.den_pos; have := j.hm; positivity, ?_⟩
  intro M hM hd K _ _ s₀ S S' hs₀ hp
  have hd' : n₀ * (j.n * j.m * m) ∣ M := (Dvd.intro_left _ rfl).trans hd
  let P : Par (i.full M hM) j :=
    { q := Fin.natAdd i.r, Y := fun c => m • δ⁻¹ • yv D M c, M := M, n₁ := m ^ 2 * c.den * j.t
      n₂ := c.num.natAbs * i.t, hM := hM, h₂ := Nat.mul_pos hc₂ (by have := i.ht; omega)
      hP := fun l => ex_c hm hM h1 h2 hd' (by
        rw [mul_comm, mul_smul, nsmul_inv _ hjn]; exact nsmul_mem (D.e_mem l) _)
      hQ := fun s => ex_c hm hM h1 h2 hd' (by rw [mul_smul]; exact nsmul_mem (j.hx s) _) }
  haveI := S.cl
  haveI := S'.cl
  haveI := S.red
  obtain ⟨mm, N, h, jj, hf, hj, hq, e⟩ := S.qp
  haveI : LocallyOfFiniteType S.π := by rw [← e]; infer_instance
  haveI : QuasiCompact S.π := by rw [← e]; infer_instance
  haveI : IsLocallyNoetherian S.X := LocallyOfFiniteType.isLocallyNoetherian S.f
  haveI : CompactSpace S.X := QuasiCompact.compactSpace_of_compactSpace S.f
  haveI : IsNoetherian S.X := {}
  have un : ∀ {T : Type} [CommRing T] (s : K →+* T) (n : ℕ), 0 < n → IsUnit (n : T) := fun s n hn => by
    simpa using ((Nat.cast_ne_zero (R := K)).2 hn.ne').isUnit.map s
  have hdis : D.dis ≠ 0 := by
    rw [Dat.dis]
    exact mul_ne_zero (Int.cast_ne_zero.mpr D.dZ_ne_zero) (Finset.prod_ne_zero_iff.mpr fun l _ =>
      Finset.prod_ne_zero_iff.mpr fun l' hl' => sub_ne_zero.mpr fun h => (Finset.ne_of_mem_erase hl') (D.sep h).symm)
  have dis : ∀ {Ω : Type} [Field Ω] (s : K →+* Ω), IsUnit ((s.comp s₀) D.dis) := fun s =>
    ((map_ne_zero_iff (s.comp s₀) (s.injective.comp hs₀)).2 hdis).isUnit
  let R : ∀ (T : Type) [CommRing T], (Sp T ⟶ pullback S.f S'.f) → Prop := fun T _ z =>
    ∃ (s : K →+* T) (u : NaiveModuliObject₃ (i.full M hM) T) (v : NaiveModuliObject₃ j T) (Φ : Hom u.X v.X),
      (z ≫ pullback.fst S.f S'.f) ≫ S.c = S.pt s u ∧ (z ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ Cond P u v Φ
  have ov : ∀ {T : Type} [CommRing T] {s : K →+* T} {u} {x : Sp T ⟶ S.X}, x ≫ S.c = S.pt s u → x ≫ S.f = spm s :=
    fun h => by rw [← Category.assoc, h, S.pt_over]
  have bc : ∀ (T T' : Type) [CommRing T] [CommRing T'] [IsNoetherianRing T] [IsNoetherianRing T'] (φ : T →+* T') z,
      R T z → R T' (spm φ ≫ z) := by
    rintro T T' _ _ _ _ φ z ⟨s, u, v, Φ, e1, e2, C⟩
    obtain ⟨u', a, ha⟩ := (ob k D T T' φ).1 _ u
    obtain ⟨v', b, hb⟩ := (ob k D T T' φ).1 _ v
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.1 hb.1
    refine ⟨φ.comp s, u', v', β Φ, ?_, ?_, C.down bcH (.isLevelBaseChange_of_baseChange ha) (.isLevelBaseChange_of_baseChange hb) (hβ Φ).1⟩
    · rw [S.pt_bc s φ u u' a ha, ← e1]; simp only [Category.assoc]
    · rw [S'.pt_bc s φ v v' b hb, ← e2]; simp only [Category.assoc]
  have fn : ∀ (T : Type) [CommRing T] [IsNoetherianRing T] z z', R T z → R T z' →
      z ≫ pullback.fst S.f S'.f = z' ≫ pullback.fst S.f S'.f → z = z' := by
    rintro T _ _ z z' ⟨s, u, v, Φ, e1, e2, C⟩ ⟨s', u', v', Φ', e1', e2', C'⟩ e
    obtain rfl : s = s' := specMap_injective₇ (by rw [← ov e1, ← ov e1', e])
    obtain ⟨a, ha⟩ := IsLevelBaseChange.of_iso ((S.pt_iff s u u').1 (by rw [← e1, ← e1', e]))
    obtain ⟨β, hβ⟩ := bcH _ _ _ _ _ _ _ _ _ _ _ ha.bc (IsLevelBaseChange.refl v').bc
    obtain ⟨θ, -, hθ⟩ := C.iso bcE isog fac (un s _ hM) (full_of_sh ob S s u _ e1)
      (C'.down bcH ha (.refl v') (hβ Φ').1)
    refine pullback.hom_ext e ?_
    rw [← cancel_mono S'.c, e2, e2']
    exact (S'.pt_iff s v v').2 ⟨θ, hθ⟩
  have rel : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [CharZero Ω] (s : K →+* Ω) (p p' : InfiniteLevelPoint₃ D (s.comp s₀))
      (u : NaiveModuliObject₃ (i.full M hM) Ω) (v : NaiveModuliObject₃ j Ω) (x : Sp Ω ⟶ S.X), Rel δ p p' → IsImageAtLevel₃ _ p u → IsImageAtLevel₃ j p' v →
      x ≫ S.c = S.pt s u → ∃ z, z ≫ pullback.fst S.f S'.f = x ∧
        (z ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v ∧ R Ω z := by
    intro Ω _ _ _ s p p' u v x hr hu hv hx
    obtain ⟨y, hy⟩ := (S'.adm s v s.injective).2 (((lv k D Ω _ j (dis s)).1 v).2 ⟨p', hv⟩)
    obtain ⟨Φ, C⟩ := cond_of_rel isog fac rc hm h1 ⟨uc, hc⟩ hc0 hc₂ he ((Dvd.intro _ rfl).trans hd) P rfl
      (fun _ => rfl) rfl rfl rfl hr hu hv
    have w : x ≫ S.f = y ≫ S'.f := by rw [ov hx, ← Category.assoc, hy, S'.pt_over]
    have hy' : (pullback.lift x y w ≫ pullback.snd S.f S'.f) ≫ S'.c = S'.pt s v := by rw [pullback.lift_snd, hy]
    exact ⟨pullback.lift x y w, pullback.lift_fst _ _ _, hy', s, u, v, Φ, by rw [pullback.lift_fst, hx], hy', C⟩
  have tot : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (x : Sp Ω ⟶ S.X),
      ∃ z, z ≫ pullback.fst S.f S'.f = x ∧ R Ω z := by
    intro Ω _ _ x
    obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (x ≫ S.f)
    haveI := cz s
    obtain ⟨u, hu⟩ := S.pt_surj s (x ≫ S.c) (by rw [hs, Category.assoc])
    obtain ⟨p, hp⟩ := ((lv k D Ω _ _ (dis s)).1 u).1 ((S.adm s u s.injective).1 ⟨x, hu.symm⟩)
    obtain ⟨p', hr⟩ := act k D Ω _ p δ (dis s)
    obtain ⟨v, hv⟩ := ent k D Ω _ j p'
    obtain ⟨z, z1, -, z2⟩ := rel Ω s p p' u v x hr hp hv hu.symm
    exact ⟨z, z1, z2⟩
  haveI : Finite (genericPoints S.X) :=
    (genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).to_subtype
  choose x hx using fun a : genericPoints S.X => ex_geom a.1
  choose z hz hz' using fun a : genericPoints S.X => tot _ (x a)
  obtain ⟨σ, hσ, -, hR⟩ := sect (pullback.fst S.f S'.f) R bc fn
    (fun a : genericPoints S.X => AlgebraicClosure (S.X.residueField a.1)) z
    ((dense_iff_closure_eq.2 genericPoints.closure).mono fun a ha =>
      Set.mem_iUnion.2 ⟨⟨a, ha⟩, IsLocalRing.closedPoint _, by rw [hz, hx]⟩)
    (by
      intro T _ _ w J φ e1 e2
      obtain ⟨s, hs⟩ := exists_ringHom_spm_eq (w ≫ pullback.fst S.f S'.f ≫ S.f)
      obtain ⟨u, hu⟩ := S.pt_surj s ((w ≫ pullback.fst S.f S'.f) ≫ S.c) (by rw [hs]; simp only [Category.assoc])
      obtain ⟨v, hv⟩ := S'.pt_surj s ((w ≫ pullback.snd S.f S'.f) ≫ S'.c)
        (by rw [hs, pullback.condition]; simp only [Category.assoc])
      obtain ⟨Φ, C⟩ := cond_desc bcE bcH isog fac ob P (un s) u v (full_of_sh ob S s u _ hu.symm) J _ φ e2
        fun b => by
          obtain ⟨s', u', v', Φ', f1, f2, C⟩ := hz' b
          obtain rfl : s' = (φ b).comp s := specMap_injective₇ (by
            rw [← ov f1, specMap_comp_eq₁₃, hs, ← e1]; simp only [Category.assoc])
          obtain ⟨a, ha⟩ := IsLevelBaseChange.of_pt ob S.toMod s u u' (by rw [← f1, hu, ← e1]; simp only [Category.assoc])
          obtain ⟨a', ha'⟩ := IsLevelBaseChange.of_pt ob S'.toMod s v v' (by rw [← f2, hv, ← e1]; simp only [Category.assoc])
          exact ⟨u', v', a, a', Φ', ha, ha', C⟩
      exact ⟨s, u, v, Φ, hu.symm, hv.symm, C⟩)
  refine ⟨σ ≫ pullback.snd S.f S'.f, by rw [Category.assoc, ← pullback.condition, reassoc_of% hσ], ?_⟩
  intro Ω _ _ _ s p p' u v x hr hu hv hx
  obtain ⟨z, z1, z2, z3⟩ := rel Ω s p p' u v x hr hu hv hx
  rw [← z2, fn Ω z (x ≫ σ) z3 (hR Ω x) (by rw [z1, Category.assoc, hσ, Category.comp_id])]
  simp only [Category.assoc]
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
noncomputable section
namespace MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
open _root_.UnitaryShimuraModels _root_.UnitaryShimuraModels.AbS MiddleDegreeVanishing.SG.PELLevelCondition
variable {k : Type} [Field k] [NumberField k] {D : Dat k}

theorem den_dvd {δ : D.G} {m : ℕ} (h : ∀ y ∈ D.Λ, m • δ • y ∈ D.Λ) {c : ℚ} (uc : RatModInt ≃+ RatModInt) (hc0 : 0 < c)
    (hc : ∀ y y', D.ψ (δ • y) (δ • y') = uc (D.ψ (c • y) y')) : c.den ∣ m ^ 2 := by
  have key : ∀ y ∈ D.Λ, (m ^ 2) • c • y ∈ D.Λ := fun y hy => (D.perf _).2 fun y' hy' => by
    have h0 := (D.perf _).1 (h y hy) _ (h y' hy')
    simp only [map_nsmul, AddMonoidHom.nsmul_apply, hc] at h0
    rw [← map_nsmul, ← map_nsmul] at h0
    have h1 := uc.injective (h0.trans (map_zero uc).symm)
    rw [map_nsmul, AddMonoidHom.nsmul_apply, pow_two, mul_nsmul]
    exact h1
  set a := c.num.natAbs with ha
  set b := c.den with hb
  have hb0 : 0 < b := c.den_pos
  have hcab : c = (a : ℚ) * (b : ℚ)⁻¹ := by
    have : ((a : ℕ) : ℚ) = c.num := by
      rw [ha, Nat.cast_natAbs, abs_of_pos (Rat.num_pos.2 hc0)]
    rw [this, ← div_eq_mul_inv]; exact (Rat.num_div_den c).symm
  have hcop : Nat.Coprime b a := (c.reduced).symm
  let l : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
  let w : D.V := (b : ℚ)⁻¹ • D.e l
  have hbw : b • w = D.e l := by
    simp only [w]; exact nsmul_inv b hb0 _
  let N := m ^ 2 * a
  have hNw : N • w ∈ D.Λ := by
    have := key _ (D.e_mem l)
    have e : (m ^ 2) • c • D.e l = N • w := by
      simp only [w, N]
      rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul, hcab]
      push_cast; ring_nf
    rwa [e] at this
  let d := Nat.gcd N b
  have hdw : d • w ∈ D.Λ := by
    have e : d • w = (Nat.gcdA N b) • (N • w) + (Nat.gcdB N b) • (b • w) := by
      rw [← natCast_zsmul, Nat.gcd_eq_gcd_ab, add_smul, mul_comm (N : ℤ), mul_comm (b : ℤ), mul_smul, mul_smul,
        natCast_zsmul, natCast_zsmul]
    rw [e, hbw]
    exact add_mem (zsmul_mem hNw _) (zsmul_mem (D.e_mem l) _)
  obtain ⟨b', hb'⟩ : d ∣ b := Nat.gcd_dvd_right N b
  have hz : b' • d • w = D.e l := by rw [← mul_nsmul, ← hb', hbw]
  have h1 := D.e_ind b' (Pi.single l 1) (d • w) hdw (by rw [hz]; simp [Pi.single_apply]) l
  rw [Pi.single_eq_same] at h1
  have hb1 : b' = 1 := by
    have := Int.natAbs_dvd_natAbs.2 h1
    simpa using this
  have hbN : b ∣ N := by
    rw [hb', hb1, mul_one]; exact Nat.gcd_dvd_left N b
  exact hcop.dvd_of_dvd_mul_right hbN

variable {i j : Lev D}

theorem level_condition_descends_of_isUnit (bcE : AbelianSchemeBaseChangeExists) (bcH : HomBaseChange) (isog : IsogOf) (fac : Factor) (ob : ObjectBaseChangeCompatibility) (p : Par i j) {T : Type}
    [CommRing T] [IsNoetherianRing T] (hM : IsUnit (p.M : T)) (hm : IsUnit (i.m : T)) (hn : IsUnit (j.n : T))
    (u : NaiveModuliObject₃ i T) (v : NaiveModuliObject₃ j T) (hF : Full p.q p.M u) (ι : Type) [Finite ι] (Ω : ι → Type)
    [∀ c, Field (Ω c)] (φ : ∀ c, T →+* Ω c) (hφ : ∀ t, (∀ c, φ c t = 0) → t = 0)
    (H : ∀ c, ∃ (u' : NaiveModuliObject₃ i (Ω c)) (v' : NaiveModuliObject₃ j (Ω c)) (a : _) (b : _) (Φ' : Hom u'.X v'.X), IsLevelBaseChange (φ c) u u' a ∧
      IsLevelBaseChange (φ c) v v' b ∧ Cond p u' v' Φ') : ∃ Φ, Cond p u v Φ := by
  obtain ⟨hs⟩ := exists_homScheme u.X v.X _ u.u.pol_isInvertible u.u.pol_veryAmple _ v.u.pol_isInvertible
    v.u.pol_veryAmple
  have un : ∀ {T T' : Type} [CommRing T] [CommRing T'] (σ : T →+* T') (n : ℕ), IsUnit (n : T) →
      IsUnit (n : T') := fun σ n h => by simpa using h.map σ
  refine hom_desc bcE bcH
    (fun T _ => {o : NaiveModuliObject₃ i T × NaiveModuliObject₃ j T // (IsUnit (p.M : T) ∧ IsUnit (i.m : T) ∧ IsUnit (j.n : T)) ∧
      Full p.q p.M o.1})
    (fun o => o.1.1.X) (fun o => o.1.2.X) (fun σ o o' a b => IsLevelBaseChange σ o.1.1 o'.1.1 a ∧ IsLevelBaseChange σ o.1.2 o'.1.2 b)
    (fun h => ⟨h.1.bc, h.2.bc⟩) ?_ (fun o => ⟨.refl _, .refl _⟩) (fun h h' => ⟨h.1.comp h'.1, h.2.comp h'.2⟩) ?_
    (fun o Φ => Cond p o.1.1 o.1.2 Φ) (fun B e C => C.down bcH B.1 B.2 e) ?_ ?_ ⟨(u, v), ⟨hM, hm, hn⟩, hF⟩ hs ι Ω φ hφ ?_
  · intro T T' _ _ σ o
    obtain ⟨u', a, ha⟩ := (ob k D T T' σ).1 i o.1.1
    obtain ⟨v', b, hb⟩ := (ob k D T T' σ).1 j o.1.2
    exact ⟨⟨(u', v'), ⟨un σ _ o.2.1.1, un σ _ o.2.1.2.1, un σ _ o.2.1.2.2⟩, o.2.2.down (.isLevelBaseChange_of_baseChange ha)⟩, a, b, .isLevelBaseChange_of_baseChange ha,
      .isLevelBaseChange_of_baseChange hb⟩
  · intro T T' _ _ σ o o₁ o₂ a₁ b₁ a₂ b₂ h₁ h₂
    obtain ⟨a, ha, ea⟩ := h₁.1.exists_levelBaseChange_comp_eq h₂.1
    obtain ⟨b, hb, eb⟩ := h₁.2.exists_levelBaseChange_comp_eq h₂.2
    exact ⟨a, b, ⟨ha, hb⟩, ea, eb⟩
  · intro T _ _ o Φ Φ' h h'
    exact h.uniq bcE isog fac o.2.1.1 o.2.1.2.2 o.2.2 h'
  · intro T _ _ o Φ ι _ Ω _ φ hφ H
    refine Cond.up bcE bcH isog fac o.2.1.2.1 Φ ι Ω φ hφ fun c => ?_
    obtain ⟨o', a, b, Φ', h, e, C⟩ := H c
    exact ⟨_, _, a, b, Φ', h.1, h.2, e, C⟩
  · intro c
    obtain ⟨u', v', a, b, Φ', h, h', C⟩ := H c
    exact ⟨⟨(u', v'), ⟨un (φ c) _ hM, un (φ c) _ hm, un (φ c) _ hn⟩, hF.down h⟩, a, b, Φ', ⟨h, h'⟩, C⟩

end MiddleDegreeVanishing.SG.HeckeGraphConditionDescent
end
end
