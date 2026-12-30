import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Stalk.CompleteSections
namespace ArtinSoluble.L.Rep.StalkComplexes
open ArtinSoluble.R TensorProduct LinearMap Function ArtinSoluble.R.Bundle Glue ArtinSoluble.Cech Cx
variable {R S P G E : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] {u : R} {f : Fin 5 → R} {m : ℕ} [AddCommGroup E] [Module S E] {T : Submonoid S}

theorem five {M1 N1 M2 N2 M3 N3 M4 N4 M5 N5 : Type}
    [AddCommGroup M1] [Module S M1] [AddCommGroup N1] [Module S N1] {v1 : M1 →ₗ[S] N1} (b1 : BijAt T v1)
    [AddCommGroup M2] [Module S M2] [AddCommGroup N2] [Module S N2] {v2 : M2 →ₗ[S] N2} (b2 : BijAt T v2)
    [AddCommGroup M3] [Module S M3] [AddCommGroup N3] [Module S N3] {v3 : M3 →ₗ[S] N3}
    [AddCommGroup M4] [Module S M4] [AddCommGroup N4] [Module S N4] {v4 : M4 →ₗ[S] N4} (b4 : BijAt T v4)
    [AddCommGroup M5] [Module S M5] [AddCommGroup N5] [Module S N5] {v5 : M5 →ₗ[S] N5} (b5 : BijAt T v5)
    (f1 : M1 →ₗ[S] M2) (g1 : N1 →ₗ[S] N2) (c1 : ∀ x, v2 (f1 x) = g1 (v1 x))
    (f2 : M2 →ₗ[S] M3) (g2 : N2 →ₗ[S] N3) (c2 : ∀ x, v3 (f2 x) = g2 (v2 x))
    (f3 : M3 →ₗ[S] M4) (g3 : N3 →ₗ[S] N4) (c3 : ∀ x, v4 (f3 x) = g3 (v3 x))
    (f4 : M4 →ₗ[S] M5) (g4 : N4 →ₗ[S] N5) (c4 : ∀ x, v5 (f4 x) = g4 (v4 x))
    (e2 : Exact f1 f2) (e3 : Exact f2 f3) (e4 : Exact f3 f4) (k2 : Exact g1 g2) (k3 : Exact g2 g3) (k4 : Exact g3 g4) : BijAt T v3 := by
  refine ⟨fun x h => ?_, fun y => ?_⟩
  · obtain ⟨t, ht, e⟩ := b4.inj (f3 x) (by simp [c3, h])
    obtain ⟨a, ha⟩ := (e3 (t • x)).1 (by simpa)
    obtain ⟨b, hb⟩ := (k2 (v2 a)).1 (by simp [← c2, ha, h])
    obtain ⟨s, hs, c, hc⟩ := b1.surj b
    obtain ⟨r, hr, e⟩ := b2.inj (s • a - f1 c) (by simp [c1, hc, hb])
    exact ⟨_, mul_mem hr (mul_mem hs ht), by simpa [mul_smul, ha, e2.apply_apply_eq_zero] using congrArg f2 e⟩
  obtain ⟨t, ht, a, ha⟩ := b4.surj (g3 y)
  obtain ⟨s, hs, e⟩ := b5.inj (f4 a) (by simp [c4, ha, k4.apply_apply_eq_zero])
  obtain ⟨x, hx⟩ := (e4 (s • a)).1 (by simpa)
  obtain ⟨b, hb⟩ := (k3 (s • t • y - v3 x)).1 (by simp [← c3, hx, ha])
  obtain ⟨r, hr, c, hc⟩ := b2.surj b
  exact ⟨_, mul_mem hr (mul_mem hs ht), f2 c + r • x, by simp [c2, hc, hb, smul_sub, mul_smul]⟩

theorem isQuasiIsoAfterInverting_quot {X Y Z : Cube S Face} {φ : Map X Y} {ψ : Map Y Z} (ses : ∀ I, ShortExactComplexes (φ.app I) (ψ.app I)) {i} (a : IsQuasiIsoAfterInverting T (cechProj X i))
    (b : IsQuasiIsoAfterInverting T (cechProj Y i)) : IsQuasiIsoAfterInverting T (cechProj Z i) := fun n => by
  have sq {X Y : Cube S Face} (φ : Map X Y) (n x) : (cechProj Y i).H n (φ.cech.H n x) = (φ.app _).H n ((cechProj X i).H n x) := by
    obtain ⟨x, h, rfl⟩ := cls_surj _ x; simp only [Hom.H_cls, cechProj_cech]
  have h := cech_shortExact ses
  have k := ses (.of i)
  refine five (a n) (b n) (a (n + 1)) (b (n + 1)) _ _ (sq φ n) _ _ (sq ψ n) (h.δ n) (k.δ n) (fun x => ?_) _ _ (sq φ _)
    (by apply h.exact₁) (by apply h.exact₂) (by apply h.exact₃) (by apply k.exact₁) (by apply k.exact₂) (by apply k.exact₃)
  rw [h.δ_natural k (cechProj X i) (cechProj Y i) (cechProj Z i) (by simp) (by simp)]

def toTwo (B : Cx S) (h : ∀ x : B.X 0, x = 0) : Hom B (two (B.d 1)) where
  f | 1 | 2 => .id | 0 | _ + 3 => 0
  comm | 0, x => show 0 = B.d 0 x by rw [h x, map_zero]
       | 1, _ | _ + 2, _ => rfl

theorem computes_cube {C C' : Cube S Face} (φ : Map C C') {v : S} {N : T2 S} (X : N.Res) [Module.Flat S X.P1] [Module.Flat S X.P2] {e : N.Hom (trunc (cech C))}
    (q : e.IsQuasiIso) (red : (truncMap φ.cech).IsRed v) (reg : IsRegular v) (tC : IsSMulRegular N.C v) (tZ : IsSMulRegular N.Z v) (L : Lives v m T E) {i}
    (fl : ∀ n, IsFlatOnLivingModules v T ((C.obj (.of i)).X n)) (r : ∀ n, Red v ((φ.app (.of i)).f n)) (qis : IsQuasiIsoAfterInverting T (cechProj C' i))
    (z : ∀ I n, n ≤ 0 ∨ 3 ≤ n → ∀ x y : (C'.obj I).X n, x = y) : Injective (X.d0.rTensor E) ∧
      ∀ x, X.d1.rTensor E x = 0 → ((cechProj C i).f 1 ∘ₗ e.c ∘ₗ X.a1).rTensor E x = 0 → x ∈ range (X.d0.rTensor E) := by
  have : IsQuasiIsoAfterInverting T (toTwo (C'.obj (.of i)) (z _ _ (.inl le_rfl) · _)) := .of_terms fun n => .of_bijective <| match n with
    | 1 | 2 => bijective_id
    | 0 | _ + 3 => ⟨fun _ _ _ => z _ _ (by omega) _ _, fun _ => ⟨0, rfl⟩⟩
  have := Divides.Stalk.isQuasiIsoMod_of q red (fun x => cech_ext fun k => z _ _ (.inl k.deg_le) _ _) (this.comp qis)
  obtain ⟨h0, h1, -⟩ := computes (B := { C := _, Z := _, d := (C.obj (.of i)).d 1 }) X
    (.comp ⟨(cechProj C i).f 1, (cechProj C i).f 2 ∘ₗ Submodule.subtype _, fun x => ((cechProj C i).comm 1 x).symm⟩ e)
    reg tC tZ (fl 1) (fl 2) (r 1) (r 2) ((φ.app _).comm 1) ((congrArg₂ _ (funext fun x => cechProj_cech φ i (e.c x)) (funext fun x => cechProj_cech φ i (e.z x).1)).mp this) L
  exact ⟨h0, fun x h => (h1 x h).1⟩

section
variable {K M Q : Type} [AddCommGroup K] [Module S K] [AddCommGroup M] [Module S M] [AddCommGroup Q] [Module S Q] {v : S}
theorem IsFlatOnLivingModules.retract (h : IsFlatOnLivingModules v T M) (i : K →ₗ[S] M) (r : M →ₗ[S] K) (e : r ∘ₗ i = .id) : IsFlatOnLivingModules v T K := fun _ _ _ _ _ _ _ a b φ inj x y eq => by
  have := congrArg (i.rTensor _) eq
  rw [T2.rTensor_lTensor, T2.rTensor_lTensor] at this
  simpa [← rTensor_comp_apply, e] using congrArg (r.rTensor _) (h a b φ inj this)

theorem IsFlatOnLivingModules.quot (h : IsFlatOnLivingModules v T M) {i : K →ₗ[S] M} (r : M →ₗ[S] K) (e : ∀ x, r (i x) = x) : IsFlatOnLivingModules v T (M ⧸ range i) :=
  IsFlatOnLivingModules.retract h (Submodule.liftQ _ (.id - i ∘ₗ r) (by rintro _ ⟨x, rfl⟩; simp [e])) (Submodule.mkQ _) (by ext; simp)
end

theorem Fl_cube_obj_X (a : Datum P G u f) (I n) : IsFlatOnLivingModules (algebraMap R S u) (mon (algebraMap R S ∘ f) I) (((a.cube (.hat u f S)).obj I).X n) := by
  have sp := (Glue.enlargeOn (le_refl a) le_rfl (le_refl I)).split
  have := sp.finiteIndex
  obtain ⟨π, mem, fix, -⟩ := sp.exists_complete_equivariant_projector S ((Coeff.hat u f S).lives I)
  have unit : IsFlatOnLivingModules (algebraMap R S u) (mon (algebraMap R S ∘ f) I) Unit := fl
  let ι := (a.W.completeSections S a.N (a.faceIndexUnion I) ((Coeff.hat u f S).M I)).subtype
  match n with
  | 0 | _ + 3 => exact unit
  | 1 => exact Fl_of_injective_ev fun E _ _ => ev_inj (ι := ι) (fun x => x.2.isFn) (π.codRestrict _ mem ∘ₗ Submodule.subtype _) fun x => Subtype.ext (fix _ x.2)
  | 2 => exact Fl_of_injective_ev fun E _ _ => ev_inj (ι := (fn S a.N (a.faceIndexUnion I) ((Coeff.hat u f S).M I)).subtype) (·.2) .id fun _ => rfl

variable [Module R E] [IsScalarTower R S E] {i : Fin 5}

theorem kill_of_mem {a b : Datum P G u f} (le : a ≤ b) {I} (eq : a.faceIndexUnion I = b.faceIndexUnion I) (A : Coeff u f S) {M V : Type} [AddCommGroup M] [Module S M]
    [AddCommGroup V] [Module S V] (ι : M →ₗ[S] b.W.completeSections S b.N (b.faceIndexUnion I) (A.M I)) (κ : b.W.completeSections S b.N (b.faceIndexUnion I) (A.M I) →ₗ[S] V)
    (z : ∀ x, κ (secMap le le_rfl 1 .id (A.lives I) x) = 0) {v : P ⊕ P → G → E} (hv : a.W.Mem a.N (a.faceIndexUnion I) v) {y o}
    (hy : ev (Submodule.subtype _ ∘ₗ ι) y = push (o ⊗ₜ ·) v) : (κ ∘ₗ ι).rTensor E y = 0 := by
  have sp (a : Datum P G u f) := (Glue.enlargeOn (le_refl a) le_rfl (le_refl I)).split
  have := (sp b).finiteIndex
  obtain ⟨π, mem, fix, -⟩ := (sp b).exists_complete_equivariant_projector S (A.lives I)
  obtain ⟨x, hx⟩ := exists_ev (S := S) (sp a) (A.lives I) o hv
  rw [rTensor_comp_apply, ← StalkComplexes.dd z x]
  refine congrArg _ (ev_inj (ι := (b.W.completeSections S b.N (b.faceIndexUnion I) (A.M I)).subtype) (fun x => x.2.isFn) (π.codRestrict _ mem ∘ₗ Submodule.subtype _)
    (fun x => Subtype.ext (fix _ x.2)) (funext₂ fun k g => ?_))
  exact (ev_r (by exact fun _ => rfl) y).trans ((congrFun₂ (hy.trans hx.symm) k g).trans (ev_r (fun x => by exact congrFun₂ (secMap_one le le_rfl .id (A.lives I) eq x) k g) x).symm)

theorem computes_quot {F : Frame G} {Pr : Probing F.ι} {p} {D : Glue.Family P G Pr.Stage u f} (h : D.Hyp p) {t a} {N : T2 S} (X : N.Res) [Module.Flat S X.P1]
    [Module.Flat S X.P2] {e : N.Hom (((D.tri (.hat u f S)).Y t).obj a)} (q : e.IsQuasiIso) (red : ((D.changeY (Coeff.red u f S) t).two.app a).IsRed (algebraMap R S u))
    (reg : IsRegular (algebraMap R S u)) (tC : IsSMulRegular N.C (algebraMap R S u)) (tZ : IsSMulRegular N.Z (algebraMap R S u)) (L : Lives u m (.powers (f i)) E) :
    Injective (X.d0.rTensor E) ∧ ∀ {M : Type} [AddCommGroup M] [Module S M] (φ : M →ₗ[S] X.P1) (α : M →ₗ[S] ((D.datum none a).cx (.hat u f S)).X 1),
      (∀ x, e.c (X.a1 (φ x)) = ((D.tri (.hat u f S)).loc t).c.app a (α x)) → ∀ {v y o}, (D.W (some t)).Mem (D.N a) (D.Q a i) v →
      ev (Submodule.subtype _ ∘ₗ face i (D.datum none a) (.hat u f S) ∘ₗ α) y = push (o ⊗ₜ ·) v →
      X.d1.rTensor E (φ.rTensor E y) = 0 → φ.rTensor E y ∈ range (X.d0.rTensor E) := by
  refine (computes_cube ((D.changeY (Coeff.red u f S) t).app a) X q red reg tC tZ (lives_up L) (i := i) ?_
    (fun n => red_coker (φ := ((D.inc _ t).app a).app (.of i)) (φ' := ((D.inc _ t).app a).app (.of i)) (by simp)
      (Family.Hyp.red_change (D := D) (some t) a (.of i) n).surj (Family.Hyp.red_change none a (.of i) n))
    (isQuasiIsoAfterInverting_quot (h.shortExact_inc_toCoker (.bar u f S) t a) (Divides.Stalk.isQuasiIsoAfterInverting_bar _ i) (Divides.Stalk.isQuasiIsoAfterInverting_bar _ i)) ?_).imp_right fun H M _ _ φ α sq v y o mem hy c => H _ c ?_
  · intro n
    obtain ⟨r, hr, -⟩ := split_piece (S := S) ((Coeff.hat u f S).lives (.of i)) (D.datum_le t a) rfl rfl (Glue.enlargeOn le_rfl le_rfl le_rfl).split n
    exact IsFlatOnLivingModules.quot (Fl_cube_obj_X (D.datum none a) (.of i) n) r hr
  · rintro I (_ | _ | _ | n) k ⟨x⟩ ⟨y⟩ <;> first | (exfalso; omega) | rfl
  rw [← rTensor_comp_apply]
  refine Eq.trans (congrArg (rTensor E · y) (LinearMap.ext fun x => ?_)) (kill_of_mem (D.datum_le t a) (I := .of i) rfl (.hat u f S) (face i _ _ ∘ₗ α)
    ((((D.inc (.hat u f S) t).toCoker.app a).app (.of i)).f 1) ((h.shortExact_inc_toCoker (.hat u f S) t a _).exact 1).apply_apply_eq_zero (by rwa [Datum.probes_of_eq_Q]) hy)
  exact (congrArg ((cechProj _ i).f 1) (sq x)).trans (cechProj_cech ((D.inc (.hat u f S) t).toCoker.app a) i (α x))

end ArtinSoluble.L.Rep.StalkComplexes
