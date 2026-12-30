import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Stalk.Quotient
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.StalkDefs
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.L.Rep.StalkComplexes
open ArtinSoluble.R TensorProduct LinearMap Function T2 ArtinSoluble.R.Bundle Glue ArtinSoluble.Cech Probing
variable {R S P G E E' : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] {u : R} {f : Fin 5 → R} {m : ℕ} {F : Frame G}
  [IsDirectedOrder F.ι] [IsAddTorsionFree S] {Pr : Probing F.ι} {p : ℕ} [Fact p.Prime] [AddCommGroup E] [Module S E] [AddCommGroup E'] [Module S E']

section
variable {N N' N'' M : T2 S} {x y : (Bar.F1 S).obj N ⊗[S] E}
def bm (φ : N.Hom N') : (Bar.F1 S).obj N ⊗[S] E →ₗ[S] (Bar.F1 S).obj N' ⊗[S] E := ((Bar.F1 S).map φ).rTensor E
def barCocycles : Submodule S ((Bar.F1 S).obj N ⊗[S] E) := ker ((Bar.res N).d1.rTensor E)
def cob : Submodule S ((Bar.F1 S).obj N ⊗[S] E) := range ((Bar.res N).d0.rTensor E)

theorem bm_bm_eq_of_comm_square (a : N.Hom N') (b : N'.Hom N'') (c : N.Hom M) (d : M.Hom N'') (h : b.comp a = d.comp c) : bm b (bm a x) = bm d (bm c x) := by
  simp only [bm, ← rTensor_comp_apply]; congr 2
  exact LinearMap.ext fun x => ((Bar.F1 S).map_map b a x).trans ((congrArg ((Bar.F1 S).map · x) h).trans ((Bar.F1 S).map_map d c x).symm)

theorem bm_mem_coc (φ : N.Hom N') (h : x ∈ barCocycles) : bm φ x ∈ barCocycles := ((Bar.hom φ).comm1_tensor E x).trans ((congrArg _ h).trans (map_zero _))
theorem bm_mem_cob (φ : N.Hom N') : x ∈ cob → bm φ x ∈ cob := fun ⟨y, e⟩ => ⟨_, ((Bar.hom φ).d0_rTensor_comm E y).trans (congrArg _ e)⟩
theorem lTensor_mem_coc (φ : E →ₗ[S] E') (h : x ∈ barCocycles) : φ.lTensor _ x ∈ barCocycles := (rTensor_lTensor (Bar.res N).d1 φ x).trans ((congrArg _ h).trans (map_zero _))

theorem map_barMap_comm (a : N.Hom N') (b : N'.Hom N'') (c : N.Hom M) (d : M.Hom N'') (h : b.comp a = d.comp c) (φ : E →ₗ[S] E') :
    TensorProduct.map ((Bar.F1 S).map b) φ (bm a x) = bm d (bm c (φ.lTensor _ x)) := by
  rw [← bm_bm_eq_of_comm_square a b c d h, ← rTensor_comp_lTensor]; exact congrArg (bm b) (rTensor_lTensor _ _ _).symm

theorem inj_of_bij {A : N.Res} {X : N'.Res} (a : Chain A X) (h : Bijective (a.H false E)) (i : Injective (A.d0.rTensor E)) : Injective (X.d0.rTensor E) := by
  rw [← ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot] at i ⊢
  exact Surjective.subsingleton (f := a.z0 E) h.2
end

section
variable {N : Two S G Pr.Stage} (h : N.Raw p) (L : F.ι)
include h

theorem flat_ho : Module.Flat S (Bar.res (N.diag L).ho).P1 ∧ Module.Flat S (Bar.res (N.diag L).ho).P2 := by
  have := h.C.1; have := h.Z.1
  have : IsAddTorsionFree (N.diag L).ho.Z := Injective.isAddTorsionFree (N.diag L).HolimCocycles.subtype.toAddMonoidHom Subtype.val_injective
  exact ⟨inferInstance, inferInstance⟩

theorem bij_ho (i) : Bijective ((Bar.hom (N.toStrict L)).H i E) := by
  obtain ⟨_, _⟩ := flat_ho h L
  obtain ⟨_, _⟩ := h.tf L
  exact ((Bar.hom _).cone (h.quasiIso_toStrict L)).2 i E

theorem cob_ho {x : (Bar.F1 S).obj (N.diag L).ho ⊗[S] E} (hx : x ∈ barCocycles) : bm (N.toStrict L) x ∈ cob ↔ x ∈ cob := cob_iff _ (bij_ho h L _) hx

omit h in
theorem cob_ρ (σ : E →ₗ[S] E) (g) {y} (m : bm (N.dρ L g).ho (σ.lTensor _ y) - y ∈ cob) :
    IsCob N.strict.bar L (TensorProduct.map (N.strict.bar.C1.ρ L g) σ (bm (N.toStrict L) y) - bm (N.toStrict L) y) := by
  have := bm_mem_cob (N.toStrict L) m
  rwa [map_sub, ← map_barMap_comm (N.toStrict L) (N.strict.ρ L g) (N.dρ L g).ho (N.toStrict L) rfl] at this

theorem cob_res {L'} (l : L ≤ L') (φ : E →ₗ[S] E') {y} (c : y ∈ barCocycles) (m : IsCob N.strict.bar L' (TensorProduct.map (N.strict.bar.C1.res l) φ (bm (N.toStrict L) y))) :
    bm (N.diagramRestriction l).ho (φ.lTensor _ y) ∈ cob := by
  rwa [← cob_ho h L' (bm_mem_coc _ (lTensor_mem_coc φ c)), ← map_barMap_comm (N.toStrict L) (N.strict.res l) (N.diagramRestriction l).ho (N.toStrict L') rfl]

theorem prodInj_of (Q : Pr.Good L) (X : (N.obj (st Q)).Res) [Module.Free S X.P0] [Module.Free S X.P1] [Module.Free S X.P2] [Module.Finite S X.P1] :
    ProdInj N.strict.bar L := fun M _ _ => by
  obtain ⟨_, _⟩ := h.tf L
  exact (pi_iff (Bar.res _) M (h.quasiIso_toStrict L)).2 ((pi_iff X M ((h.isQis L).π Q)).1 (pi_free X M))
end

theorem cob_Y {X Y : Two S G Pr.Stage} (loc : X.Hom Y) (L) (φ : E →ₗ[S] E') {y} (m : bm (loc.diag L).ho (φ.lTensor _ y) ∈ cob) :
    IsCob Y.strict.bar L (TensorProduct.map (loc.strict.bar.f1.app L) φ (bm (X.toStrict L) y)) := by
  have := bm_mem_cob (Y.toStrict L) m
  rwa [← map_barMap_comm (X.toStrict L) (loc.strict.app L) (loc.diag L).ho (Y.toStrict L) rfl] at this

theorem isSMulRegular_homotopyLimit {X Y : Two S G Pr.Stage} {φ : X.Hom Y} {v : S} (hS : RingHyp p v) (red : ∀ a, (φ.app a).IsRed v) (L) :
    IsRegular v ∧ IsSMulRegular (X.diag L).ho.C v ∧ IsSMulRegular (X.diag L).ho.Z v :=
  ⟨isLeftRegular_iff_isRegular.1 (isLeftRegular_iff_right_eq_zero_of_mul.2 hS.regular), .of_right_eq_zero_of_smul fun _ e => funext fun a => (red _).tfC _ (congrFun e a),
    .of_right_eq_zero_of_smul fun _ e => Diag.holimCocycles_ext (fun a => (red _).tfZ _ congr($e.1.1 a)) fun a b l => (red _).tfC _ congr($e.1.2 a b ⟨l⟩)⟩

section
variable {N N' : T2 S} {a b : Datum P G u f} {A : Coeff u f S} (i : Fin 5)

def sec (e : N.Hom (trunc (a.cx A))) : (Bar.F1 S).obj N ⊗[S] E →ₗ[S] P ⊕ P → G → A.M (.of i) ⊗[S] E :=
  ev (Submodule.subtype _ ∘ₗ face i a A ∘ₗ e.c ∘ₗ Bar.a1 N)

variable {e : N.Hom (trunc (a.cx A))} {e' : N'.Hom (trunc (b.cx A))} {φ : N.Hom N'} {y : (Bar.F1 S).obj N ⊗[S] E}

theorem sec_l (σ : E →ₗ[S] E') {o v} (h : sec i e y = push (o ⊗ₜ ·) v) : sec i e (σ.lTensor _ y) = push (o ⊗ₜ ·) (push σ v) := ev_l σ h

theorem sec_supp {k} (m : k ∉ (a.faceIndexUnion (.of i)).disjSum (a.faceIndexUnion (.of i))) (g) : sec i e y k g = 0 :=
  ev_zero (fun x => (face i a A (e.c (Bar.a1 N x))).2.isFn.supp k m g) y

variable (h : a ≤ b) (g : G) (sq : ∀ x, e'.c (φ.c x) = (cxMap h g A.id).f 1 (e.c x))
include sq

theorem section_barMap {k} (m : k ∈ (a.faceIndexUnion (.of i)).disjSum (a.faceIndexUnion (.of i))) (g') : sec i e' (bm φ y) k g' = sec i e y k (g⁻¹ * g') :=
  ev_r (fun x => show (face i b A (e'.c (Bar.a1 N' ((Bar.F1 S).map φ x)))).1 k g' = _ by rw [Bar.a1_map, sq]; exact face_map h g A _ m g') y

theorem sec_same (eq : b.faceIndexUnion (.of i) = a.faceIndexUnion (.of i)) : sec i e' (bm φ y) = act g (sec i e y) := funext₂ fun _ _ =>
  (em _).elim (section_barMap i h g sq · _) fun m => (sec_supp i (eq ▸ m) _).trans (sec_supp i m _).symm

theorem sec_inj (z : sec i e' (bm φ y) = 0) : sec i e y = 0 := funext₂ fun k x =>
  (em (k ∈ (a.faceIndexUnion (.of i)).disjSum (a.faceIndexUnion (.of i)))).elim (fun m => by simpa [z] using (section_barMap (y := y) i h g sq m (g * x)).symm) (sec_supp i · _)
end

variable {D : Glue.Family P G Pr.Stage u f} (hS : RingHyp p (algebraMap R S u)) [Module R E] [IsScalarTower R S E] {i : Fin 5} {L : F.ι}
include hS

theorem computes_Y (h : D.Hyp p) {t} (raw : ((D.tri (.hat u f S)).Y t).Raw p) (red : ∀ a, ((D.changeY (Coeff.red u f S) t).two.app a).IsRed (algebraMap R S u))
    (lives : Lives u m (.powers (f i)) E) (Q : Pr.Good L) : Injective ((Bar.res (((D.tri (.hat u f S)).Y t).diag L).ho).d0.rTensor E) ∧
    ∀ y ∈ barCocycles, ∀ {v o}, (D.W (some t)).Mem (D.N (st Q)) (D.Q (st Q) i) v →
      sec (E := E) (a := D.datum none (st Q)) (A := .hat u f S) i (((D.sys (.hat u f S) none).two.diag L).π Q) y = push (o ⊗ₜ ·) v →
      bm (((D.tri (.hat u f S)).loc t).diag L).ho y ∈ cob := by
  obtain ⟨_, _⟩ := flat_ho raw L
  obtain ⟨reg, tC, tZ⟩ := isSMulRegular_homotopyLimit hS red L
  exact (computes_quot h (Bar.res _) ((raw.isQis L).π Q) (red _) reg tC tZ lives).imp_right fun H y c v o mem e =>
    H ((Bar.F1 S).map (((D.tri (.hat u f S)).loc t).diag L).ho) ((((D.tri (.hat u f S)).X.diag L).π Q).c ∘ₗ Bar.a1 ((D.tri (.hat u f S)).X.diag L).ho)
      (fun x => congrFun (Bar.a1_map (((D.tri (.hat u f S)).loc t).diag L).ho x) Q) mem e (bm_mem_coc (((D.tri (.hat u f S)).loc t).diag L).ho c)

theorem computes_ho {w} (raw : (D.sys (.hat u f S) w).two.Raw p) (red : ∀ a, ((D.change (Coeff.red u f S) w).two.app a).IsRed (algebraMap R S u))
    (lives : Lives u m (.powers (f i)) E) (Q : Pr.Good L) :
    letI s := sec (E := E) (a := D.datum w (st Q)) (A := .hat u f S) i (((D.sys (.hat u f S) w).two.diag L).π Q)
    Injective ((Bar.res ((D.sys (.hat u f S) w).two.diag L).ho).d0.rTensor E) ∧ (∀ x ∈ barCocycles, s x = 0 ↔ x ∈ cob) ∧
      ∀ v, (D.W w).Mem (D.N (st Q)) (D.Q (st Q) i) v → (∀ q g, v (.inl q) g = 0) → ∃ x ∈ barCocycles, s x = push (unit S u f i ⊗ₜ ·) v := by
  obtain ⟨_, _⟩ := flat_ho raw L
  obtain ⟨reg, tC, tZ⟩ := isSMulRegular_homotopyLimit hS red L
  obtain ⟨a, b, c⟩ := computes_face (a := D.datum w (st Q)) (Bar.res ((D.sys (.hat u f S) w).two.diag L).ho) ((raw.isQis L).π Q) (red _) reg tC tZ lives
    (ι := Submodule.subtype _ ∘ₗ face i (D.datum w (st Q)) (.hat u f S) ∘ₗ (((D.sys (.hat u f S) w).two.diag L).π Q).c ∘ₗ Bar.a1 ((D.sys (.hat u f S) w).two.diag L).ho) fun _ => rfl
  exact ⟨a, fun x h => (b x h).symm, c⟩

end ArtinSoluble.L.Rep.StalkComplexes
