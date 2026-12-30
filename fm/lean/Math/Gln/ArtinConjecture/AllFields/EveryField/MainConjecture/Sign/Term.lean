import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sign.Value
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sign.Limit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.CoreDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Limit
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.XiElementPart02
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Values
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Star
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Integers
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring.Norm
noncomputable section
namespace ArtinAllFields.EF.MC.CharacterRelations
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Iwasawa IsLocalRing Filter Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {B : Base p} {K : Fld E} {X S S₀ S₁ T : K.Lev} {R R' O ι : Type} [CommRing R] [IsCNL R] [PComplete p R]
  [CommRing R'] [IsCNL R'] [PComplete p R'] [CommRing O] [IsCNL O] [PComplete p O] [Ints p O] [Fintype ι] [DecidableEq ι]

def low (l : S ≤ T) : T.LevelClassGroup →ₜ* S.LevelClassGroup := Cl.map le_rfl l
theorem low_toCl (l : S ≤ T) (g) : low l (T.toCl g) = S.toCl g := (congrArg (low l) (cl_coe g).symm).trans ((Cl.map_cl le_rfl l g.2).trans (cl_coe g))
def raise (l : S ≤ T) (U : OpenSubgroup S.LevelClassGroup) : OpenSubgroup T.LevelClassGroup := U.comap (low l).toMonoidHom (low l).continuous
theorem mem_raise (l : S ≤ T) (U g) : T.toCl g ∈ raise l U ↔ S.toCl g ∈ U := by rw [← low_toCl l]; rfl

variable (X) in
def Triv (U : OpenSubgroup S.LevelClassGroup) : Prop := ∀ w ∈ X, ∀ g : K.G, ↑g ∈ w.D → S.toCl g ∈ U

theorem Triv.supp {U : OpenSubgroup S.LevelClassGroup} (h : Triv X U) (l : X ≤ S) (b : 𝔸 R X.H) : Supp U (glob X S b) :=
  BoundaryRing₂.supp_mono (supp_glob l b) (show localIn S.toCl X.set ≤ U.toSubgroup from iSup₂_le fun w hw => Subgroup.map_le_iff_le_comap.2 (h w hw))

variable (B) in
theorem Triv.xi [B.Over K.G] {U : OpenSubgroup S.LevelClassGroup} (h : Triv X U) (l : X ≤ S) {x : MatRep K.G ι R} (hx : Small S x) (t j) (f : R →+* R') [IsLocalHom f] :
    Sim U (measureRingMap f (Xi B t j x S)) (Xi B t (f.comp j) (x.map f) S) := by
  obtain ⟨b, hb, k⟩ := Xi_map B t j hx l f
  obtain ⟨u, hu, e⟩ := k S le_rfl
  exact ⟨u, _, hu, hb.map _, h.supp l b, e⟩

variable (X S₁) in
structure Term where
  F : Fld E
  ex : IsInGaloisPExtension K F
  unr : UnramOutside K.G F.G S₁.set
  S : F.Lev
  le : S.set ⊆ S₁.set
  (U V : OpenSubgroup S.LevelClassGroup)
  triv : Triv (X.above ex.le) U
  φ : S.LevelClassGroup ⧸ V.toSubgroup → ℤ

variable (X S₁) in
structure Setup where
  mod : Mod X S₁
  T : K.Lev
  T' : ℕ → K.Lev
  st : Stages T T'
  le : S₁ ≤ T
  le' : ∀ m, Mod S₁ (T' m)
  𝒢 : Gauss p T.LevelClassGroup

namespace Term
variable (t : Term X S₁) (l : S₁ ≤ T) (D : Setup X S₁)

def Δ : Type := t.S.LevelClassGroup ⧸ t.V.toSubgroup
instance : CommGroup t.Δ := inferInstanceAs (CommGroup (_ ⧸ _))
instance : TopologicalSpace t.Δ := inferInstanceAs (TopologicalSpace (_ ⧸ _))
instance : DiscreteTopology t.Δ := inferInstanceAs (DiscreteTopology (_ ⧸ _))
instance : Fintype t.Δ := Fintype.ofFinite (t.S.LevelClassGroup ⧸ t.V.toSubgroup)
theorem pg : IsPGroup p t.Δ := QuotientGroup.mk_surjective.forall.2 fun g => (IsFiniteZpModule.pow_mem t.V g).imp fun _ => (QuotientGroup.eq_one_iff (N := t.V.toSubgroup) _).2

def q : t.S.LevelClassGroup →ₜ* t.Δ := ⟨QuotientGroup.mk' _, QuotientGroup.continuous_mk⟩
def fn : K.G → ℤ := ind K fun g => t.φ (t.q (t.S.toCl g)) * virtualCharacter t.U g
abbrev lv (T : K.Lev) : t.F.Lev := T.above t.ex.le
abbrev rep (x : MatRep K.G ι R) : MatRep t.F.G ι R := x.pull (Fld.res t.ex.le).toMonoidHom
def ν (T : K.Lev) : (t.lv T).LevelClassGroup →ₜ* T.LevelClassGroup := Cl.map t.ex.le subset_rfl
def π : (t.lv T).LevelClassGroup →ₜ* t.Δ := t.q.comp (low (t.le.trans l))
def W : OpenSubgroup (t.lv T).LevelClassGroup := raise (t.le.trans l) t.U
def log (θ : 𝔸 R (t.lv D.T).LevelClassGroup) : D.𝒢.Λ → R := LogPushforward D.𝒢 (t.ν _) (t.π D.le) (t.W D.le) t.φ θ

theorem triv' : Triv (t.lv X) (t.W l) := fun w hw g hg => (mem_raise ..).2 (t.triv w hw g hg)
theorem index : (t.W l).index = t.U.index := t.U.toSubgroup.index_comap_of_surjective (Cl.map_surjective _ (t.le.trans l))
theorem virt_W_eq_virt_U : virtualCharacter (t.W l) = virtualCharacter t.U := funext fun g => by classical exact if_congr (mem_raise ..) rfl (by rw [index])
theorem st : Stages (t.lv D.T) fun m => t.lv (D.T' m) := ⟨D.st.1, D.st.2⟩
include l in
theorem unr' : UnramOutside K.G t.F.G T.set := fun w h => t.unr w fun m => h (l m)

theorem prim [B.Over K.G] {x : MatRep K.G ι R} {s j} (hx : Small S₁ x) (h : IsPrimitive (Xi B s j x D.T)) : Prim (t.ν D.T) (Xi B s j (t.rep x) _) :=
  primitive_norm B s j (fun _ : Unit => t.ex) (fun _ => t.unr' D.le) (hx.mono D.le) h ()

variable {a' : ∀ m, 𝔸 R (t.lv (D.T' m)).LevelClassGroup} {a : 𝔸 (UltraRing R) (t.lv D.T).LevelClassGroup}

theorem lim_coeff (hK : IsFixedField K.G) (h : IsLim a' a) (δ) :
    IsLim (fun m => (sp (t.ν _) (t.π (D.le' m).1) (a' m)).coeff δ) ((sp (t.ν _) (t.π D.le) a).coeff δ) :=
  isLim_coeff_splitHom hK t.ex D.st h (fun _ => Cl.map_cl _ _) (fun _ _ => Cl.map_cl _ _)
    (fixedTest (T := t.lv D.T) (T' := fun m => t.lv (D.T' m)) t.ex.fixed (fun w m => D.mod.2 w (t.le m)) (t.le.trans D.le) (fun m => t.le.trans (D.le' m).1) t.q).lim δ

theorem isLim_measureNorm_term (h : IsLim a' a) : IsLim (fun m => nm (t.W (D.le' m).1) (a' m)) (nm (t.W D.le) a) := by
  let t' : Term X S₁ := { t with V := t.U, φ := 0 }
  have e {T : K.Lev} (l : S₁ ≤ T) : t.W l = DeterminantLimit.openKernel (t'.π l) := OpenSubgroup.ext fun _ => (QuotientGroup.eq_one_iff (N := t.U.toSubgroup) _).symm
  simp only [e D.le, fun m => e (D.le' m).1]
  exact DeterminantLimit.isLim_measureNorm_openKernel t.ex.fixed (t.st D) h (fixedTest t.ex.fixed (fun w m => D.mod.2 w (t.le m)) (t.le.trans D.le) (fun m => t.le.trans (D.le' m).1) t'.q)
    (QuotientGroup.mk_surjective.comp (Cl.map_surjective _ (t.le.trans D.le)))

variable [Fact (p ≠ 2)]

theorem mult {I A : Type} [Fintype I] [CommRing A] [Module.Flat ℤ A] (t : I → Term X S₁) (c : Cyc fun i => (t i).Δ) {Y} (le : Y ⊆ X.set)
    {θ : ∀ i, Iwasawa A ((t i).lv T).LevelClassGroup} (h : Inductive K Y (fun i => (t i).lv T) θ) {n}
    (hn : n ∈ rels K (fun i => ((t i).q.comp (t i).S.toCl).toMonoidHom) fun i => virtualCharacter (t i).U) :
    c.Mult n (fun i => sp ((t i).ν T) ((t i).π l) (nm ((t i).W l) (θ i))) fun i => sp ((t i).ν T) ((t i).π l) (θ i ^ ((t i).W l).index) :=
  mult_of_inductive (ρ := fun i => ((t i).q.comp (t i).S.toCl).toMonoidHom) (fun i => (t i).ex) (fun i => (t i).W l) h c (fun i w hw => (t i).triv' l w (le hw)) T.toCl.toMonoidHom
    (fun i g => (congrArg ((t i).ν T) (cl_coe g).symm).trans ((Cl.map_cl (t i).ex.le subset_rfl g.2).trans (cl_of_mem _)))
    (fun i g => congrArg (t i).q (low_toCl _ g)) (by simpa only [virt_W_eq_virt_U] using hn)

instance [h : B.Over K.G] : B.Over t.F.G := ⟨fun _ m => h.1 (t.ex.le m), fun _ m => h.2 (t.ex.le m)⟩

theorem log_xi [B.Over K.G] {x : MatRep K.G ι R} {s j} (hx : Small S₁ x) (h : IsPrimitive (Xi B s j x D.T)) (f : R →+* R') [IsLocalHom f] :
    Prim (t.ν D.T) (Xi B s (f.comp j) (t.rep (x.map f)) _) ∧ ∀ k, t.log D (Xi B s (f.comp j) (t.rep (x.map f)) _) k = f (t.log D (Xi B s j (t.rep x) _) k) :=
  have e := (sim_equivalence (p := p) _).symm ((t.triv' D.le).xi B (S := t.lv D.T) (D.mod.1.trans D.le) ((hx.mono D.le).res t.ex.le) s j f)
  have pr := (prim_map f).2 (t.prim D hx h)
  ⟨pr.sim e, fun _ => (lg_eq_of_sim t.pg pr e).trans (lg_amap_eq_map_lg t.pg (t.prim D hx h) f)⟩

theorem selmer [B.Over K.G] {x : MatRep K.G ι R} {s j} (hx : Small S₁ x) (pr : IsPrimitive (Xi B s j x D.T)) {S₀ : t.F.Lev} (l : S₀.set ⊆ S₁.set) {θ J}
    (sel : SelmerMod B s j (t.lv X) S₀ (t.rep x) θ J) (h : IsLim (fun m => θ (t.lv (D.T' m))) a) :
    Prim (t.ν D.T) a ∧ ∀ k, t.log D a k - algebraMap R _ (t.log D (Xi B s j (t.rep x) _) k) ∈ J.map (algebraMap R _) := by
  obtain ⟨R', _, _, _, _, _, r, one, b, hb, H⟩ := sel
  obtain ⟨pr, lx⟩ := t.log_xi D hx pr (algebraMap R R')
  have sm {T : K.Lev} (l : S₁ ≤ T) := ((hx.map (algebraMap R R')).mono l).res t.ex.le
  obtain ⟨u, hu, e⟩ := IsLim.sim B s ((algebraMap R R').comp j) (X := t.lv X) t.ex.fixed (t.st D) (sm D.le) (.of_forall fun m => sm (D.le' m).1)
    (repLim_const (S := t.lv S₁) t.ex.fixed D.mod.2 (sm le_rfl).1) (DeterminantLimit.lim_map t.ex.fixed (t.st D) h (algebraMap R R')) (fun w m => D.mod.2 w (D.mod.1 m))
    (D.mod.1.trans D.le) b (.of_forall fun _ _ => rfl) (.of_forall fun m => H _ ⟨l.trans (D.le' m).1, (D.le' m).2⟩) (sm le_rfl) D.mod.2
  rw [map_mul, ← mul_assoc] at e
  replace e : Sim (t.W D.le) (measureRingMap (UltraRing.map (algebraMap R R')) a) _ :=
    ⟨u, _, hu, (hb.map (glob _ _)).map (measureRingMap _), BoundaryRing₂.supp_map ((t.triv' D.le).supp (S := t.lv D.T) (D.mod.1.trans D.le) b) _, e⟩
  have pr' := (prim_map (algebraMap R' (UltraRing R'))).2 pr
  have pa := (prim_map _).1 (pr'.sim e)
  refine ⟨pa, fun k => Ideal.map_mono (fun y (hy : algebraMap R R' y = 0) => ?_) (ultra_ker (algebraMap R R') ?_)⟩
  · simpa [Algebra.smul_def, hy, one, Ideal.Quotient.eq_zero_iff_mem] using (r.map_smul y 1).symm
  · rw [map_sub, UltraRing.map_algebraMap, ← lx, sub_eq_zero]
    exact (lg_amap_eq_map_lg t.pg pa _).symm.trans ((lg_eq_of_sim t.pg pr' e).trans (lg_amap_eq_map_lg t.pg pr _))

end Term

variable [B.Over K.G] [Fact (p ≠ 2)] (𝔤 : Ground B K) (D : Setup 𝔤.X S₁) (k : D.𝒢.Λ)

def pairs (x : MatRep K.G ι O) : Submodule ℤ ((K.G → ℤ) × UltraRing O) := .span ℤ {y | ∃ (t : Term 𝔤.X S₁) (S₀ : t.F.Lev) (θ : Sys t.F O) (Θ : _),
  S₀.set ⊆ S₁.set ∧ HasValues B (𝔤.chr O t.ex.le) 𝔤.X.set S₀ (t.rep x) θ ∧ IsLim (fun m => θ (t.lv (D.T' m))) Θ ∧ Prim (t.ν D.T) Θ ∧
    y = (t.fn, t.log D Θ k - algebraMap O _ (t.log D (Xi B 𝔤.t Ints.unr (t.rep x) _) k))}

theorem pairs_eq {x : MatRep K.G ι O} (hx : Small S₁ x) (pr : IsPrimitive (Xi B 𝔤.t Ints.unr x D.T)) {f v v'} (h : (f, v) ∈ pairs 𝔤 D k x)
    (h' : (f, v') ∈ pairs 𝔤 D k x) : v = v' := by
  obtain ⟨n, z, y, e⟩ := Submodule.mem_span_set'.1 (Submodule.sub_mem _ h h')
  choose t S₀ θ Θ le val lim pΘ hy using fun i => (y i).2
  simp only [hy, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, Prod.mk_sub_mk, sub_self, smul_sub, Finset.sum_sub_distrib] at e
  have := Ints.isDomain p O; have := Ints.charZero p O; have := Ints.isDiscreteValuationRing_integers₂ p O
  have := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective O (UltraRing O))
  have := Module.Flat.trans ℤ O (𝕆 O)
  obtain ⟨c⟩ := nonempty_cyc fun i => (t i).Δ
  have s := inSpan (ρ := fun i => ((t i).q.comp (t i).S.toCl).toMonoidHom) (φ := fun i δ => z i * (t i).φ δ) (fun i => (t i).ex) (fun i => (t i).U)
    (.trans (Finset.sum_congr rfl fun i _ => by simp only [mul_assoc]; exact funext (ind_map (t i).ex (.mulLeft (z i)) _)) e.1)
  have e₁ : ∑ i, z i • (t i).log D (Θ i) k = 0 := s.sum_smul_pushLog_eq_zero (fun i => (t i).pg) c (fun i => (t i).π D.le) (fun i => (t i).W D.le) pΘ (fun n hn => by
    refine lim_mult 𝔤.field D.st (fun m => Term.mult (D.le' m).1 t c subset_rfl (θ := fun i => θ i _) ?_ hn)
      (fun i => (t i).lim_coeff D 𝔤.field ((t i).isLim_measureNorm_term D (lim i))) fun i => (t i).lim_coeff D 𝔤.field ?_
    · refine inductive_of_values B (X := 𝔤.X) (ψ₀ := (Units.map (Ints.unr (O := O)).toMonoidHom).comp 𝔤.ψ₀) (fun i => (t i).ex) (fun i => (t i).unr' (D.le' m).1)
        (hx.mono (D.le' m).1) (fun g m => ?_) (fun g => ?_) (fun i => ⟨(le i).trans (D.le' m).1, (D.le' m).2⟩) val
      · exact (congrArg (Units.map _) (𝔤.has g m)).trans (map_one _)
      · exact Ideal.mem_of_dvd _ (by simpa using map_dvd (Ints.unr (O := O)) (𝔤.one g)) (Ints.p_mem p O)
    · simp only [Term.index]; exact DeterminantLimit.lim_pow (t i).ex.fixed ((t i).st D) (lim i) _) k
  obtain ⟨u, hu, ind⟩ : ∃ u : ∀ i, 𝕀 O ((t i).lv D.T).LevelClassGroup, (∀ i, IsUnit (u i)) ∧
      Inductive K (pPlaces p) (fun i => (t i).lv D.T) fun i => inc O _ (u i) * Xi B 𝔤.t Ints.unr ((t i).rep x) _ := by
    apply Xi_inductive B 𝔤.t Ints.unr (fun i => (t i).ex) (fun i => (t i).unr' D.le) (hx.mono D.le) <;> exact pr
  have pu (i : Fin n) : Prim ((t i).ν D.T) (inc O _ (u i)) := .unit ((hu i).map _)
  have e₂ : ∑ i, z i • (t i).log D (Xi B 𝔤.t Ints.unr ((t i).rep x) _) k = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (s.sum_smul_pushLog_eq_zero (fun i => (t i).pg) c (fun i => (t i).π D.le) (fun i => (t i).W D.le)
      (fun i => (pu i).mul ((t i).prim D hx pr)) (fun n => Term.mult D.le t c 𝔤.X.isLevel.2 ind) k)
    exact congrArg (z i • ·) ((pushLog_mul (t i).pg (pu i) ((t i).prim D hx pr)).trans (add_eq_right.2 (lg_inc_eq_zero_of_isUnit (t i).pg (hu i)))).symm
  rw [← sub_eq_zero, ← e.2]
  simp only [← map_zsmul, ← map_sum, e₁, e₂, map_zero, sub_self]

end ArtinAllFields.EF.MC.CharacterRelations
