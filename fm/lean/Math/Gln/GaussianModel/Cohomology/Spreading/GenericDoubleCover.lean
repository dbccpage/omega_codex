import Gln.GaussianModel.Cohomology.Spreading.LiftingCorrespondences
import Gln.GaussianModel.Cohomology.Spreading.GenericClasses
import Gln.GaussianModel.Cohomology.Spreading.OddPart
import Gln.GaussianModel.Cohomology.GenericFibre.RationalFunctionField.Substitution

noncomputable section

namespace GaussianCohomology.Spread

open RamanujanBound Variety Function GaussianFoundations.Laurent ClassSpace CorrespondenceSpace

variable {k K R R' σ : Type} [Field k] [Field K] [Algebra k K] [OpField R] [OpField R'] [Algebra k R] [Algebra k R'] [Algebra K R'] [IsScalarTower k K R']
  [Fintype σ] {i : R →ₒ[k] R'} {T X : Variety k} [T.Projective] [T.IsSmooth] [X.Projective] [X.IsSmooth]

variable (K i) in
theorem semilinear (c : k) : i.toOpHom (algebraMap k R c) = algebraMap K R' (algebraMap k K c) := (i.commutes' c).trans (IsScalarTower.algebraMap_apply ..)

theorem denseRange_change {t : σ → K} (v : Variables k t) (r : IsRational K i) : DenseRange (change (X.extendMap K) i.toRingHom) := by
  obtain ⟨j, _, e, gen⟩ := exists_genericFibre v (ground_extend K X)
  have := gen.finiteTor
  have := Map.finiteTor_smooth (X := X.extend K) ((X.fst (space k (Option σ))).baseChange K)
  refine (gen.denseRange r).mono (Set.range_subset_iff.2 ((bijective_bundle X R rfl).2.forall.2 fun a => ⟨∑ n, a n, ?_⟩))
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [generic_twist, (gen.deg_eq_zero (g := (0, (n : ℤ)))).2 ⟨n, show (n : ℤ) • ((0, 1) : X.G × ℤ) = (0, (n : ℤ)) by simp⟩, twist_zero,
    generic_pull, generic_eq _ _ (ground_extend K X) (.id _) e.symm, pull_id]
  rfl

omit [X.Projective] [X.IsSmooth] in
theorem exists_double {f : X.Form} {s : σ → X.A} (hs : Submodule.span k (.range s) = X.deg (f.deg + f.deg)) (t : σ → K) :
    ∃ D : (X.extend K).Double f.deg, D.f = (X.extendMap K).ring f.val ∧ D.Q = ∑ a, t a • (X.extendMap K).ring (s a) :=
  ⟨⟨_, ∑ a, t a • (X.extendMap K).ring (s a), (X.extendMap K).map_mem f.mem,
    sum_mem fun a _ => Submodule.smul_mem _ _ ((X.extendMap K).map_mem (hs.le (Submodule.subset_span ⟨a, rfl⟩)))⟩, rfl, rfl⟩

variable (K i) in
abbrev up : CorrespondenceSpace T X R →L[ℝ] CorrespondenceSpace (T.extend K) (X.extend K) R' := change ((ground_extend K T).prodMap (ground_extend K X)) i.toRingHom

theorem pull_up {f : X.Form} {φ : CorrespondenceSpace T X R} (z : pull ((Map.id T).prodMap (X.cutMap (.span {f.val}))) φ = 0) :
    pull ((Map.id _).prodMap (cutMap _ (.span {((X.extendMap K).form f).val}))) (up K i φ) = 0 := by
  have gT := ground_extend K T
  have gX := ground_extend K X
  obtain ⟨y, gY, w⟩ := gX.exists_cut (.span {f.val}) (.span {((X.extendMap K).form f).val}) (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  rw [up, ← change_pull ((gT.prod gX).changes _ (semilinear K i)) ((gT.prod gY).changes _ (semilinear K i)) ((Map.id T).prodMap (X.cutMap _))
    ((Map.id _).prodMap (cutMap _ _)) (Motive.square_pair gT gX (gT.fst_prodMap gY) (Motive.square_comp w (gT.snd_prodMap gY))), z, map_zero]

omit [Algebra k K] in
theorem exists_descend [Algebra K R] {τ : k →+* K} (S : ∀ c, OpHom.id R (algebraMap k R c) = algebraMap K R (τ c)) {T' X' : Variety K} [T'.Projective] [T'.IsSmooth]
    [X'.Projective] [X'.IsSmooth] {t : Map T' T} {x : Map X' X} (gT : t.Ground τ) (gX : x.Ground τ) {h l} (D : X.Double h) (C : X'.Double l) [D.cover.IsSmooth]
    [C.cover.IsSmooth] (e : x.deg h = l) (ef : x.ring D.f = C.f) (eQ : x.ring D.Q = C.Q) (ψ' : CorrespondenceSpace T' C.cover R) :
    ∃ ψ : CorrespondenceSpace T D.cover R, ∀ G a, 2 * G ⬝ ψᵀ ⊚ odd R D ⊚ mult (pull D.proj a) ⊚ ψ = change (gT.prodMap gT) (OpHom.id R).toRingHom G ⬝
      (ψ' - pull ((Map.id T').prodMap C.inv) ψ')ᵀ ⊚ mult (pull C.proj (change x (OpHom.id R).toRingHom a)) ⊚ ψ' := by
  obtain ⟨c, gC, cp, ci⟩ := exists_ground_cover D C e ef eQ gX
  obtain ⟨ψ, rfl⟩ := (bijective_change ((gT.prod gC).changes (OpHom.id R).toRingHom S) bijective_id).2 ψ'
  refine ⟨ψ, fun G a => ?_⟩
  rw [← change_dot (gT.prod gT) S, change_comp gT gC gT S, change_comp gT gC gC S, change_comp gT gC gC S, change_transpose gT gC S, change_mult gC S,
    change_pull (gX.changes _ S) (gC.changes _ S) D.proj C.proj cp, pull_inv]
  simp only [odd, map_smul, map_sub, change_Δ gC S, change_graph gC gC S _ _ ci, transpose_comp, transpose_inv, smul_apply, sub_apply, Δ_comp, CorrespondenceSpace.comp_assoc,
    smul_eq_mul]
  ring

variable [Algebra (MvPolynomial σ k) K] [IsScalarTower k (MvPolynomial σ k) K] [IsFractionRing (MvPolynomial σ k) K]

variable (k K) in
abbrev var (a : σ) : K := algebraMap (MvPolynomial σ k) K (.X a)

open MvPolynomial in
variable (σ) in
theorem exists_substitution {L F : Type} [Field L] [Algebra k L] [Algebra K L] [IsScalarTower k K L] [OpField F] [Algebra K F] [Algebra L F] [IsScalarTower K L F]
    {j : R' →ₒ[K] F} {s : Unit → L} (r : IsRational K i) (r' : IsRational L j) (v : Variables K s) :
    ∃ (τ : K →ₐ[k] L) (ρ : R' →ₒ F), (∀ a : σ, τ (var k K a) = s () * algebraMap K L (var k K a)) ∧ (∀ x, ρ (i x) = j (i x)) ∧
      ∀ c, ρ (algebraMap K R' c) = algebraMap L F (τ c) := by
  let u : MvPolynomial σ k →ₐ[k] MvPolynomial Unit K := aeval fun a => .X () * C (var k K a)
  have back : ((aeval (R := K) fun _ => (1 : K)).restrictScalars k).comp u = IsScalarTower.toAlgHom k _ K := by ext; simp [u]
  have inj : Injective (((aeval (R := K) s).restrictScalars k).comp u) :=
    fun p q e => IsFractionRing.injective _ K <| congr($back p).symm.trans <|
      (congrArg (aeval (R := K) fun _ : Unit => (1 : K)) (@v.indep (u p) (u q) e)).trans (AlgHom.congr_fun back q)
  let τ : K →ₐ[k] L := IsFractionRing.liftAlgHom inj
  obtain ⟨ρ, h⟩ := r.exists_hom (j.toOpHom.comp i.toOpHom) (((algebraMap L F).codRestrict (lying F ∅) fun c => Lies.of_fixed (RamanujanBound.smul_algebraMap · c)).comp τ.toRingHom)
    (fun c => (congrArg (algebraMap L F) ((τ.commutes c).trans (IsScalarTower.algebraMap_apply k K L c))).trans
      ((congrArg j.toOpHom (semilinear K i c)).trans (semilinear L j _)).symm) fun ι _ w m ne => by
    obtain ⟨c, ne, l⟩ := r'.indep w (fun a => (m a).elim fun c e => ⟨τ c, e⟩) ne
    obtain ⟨d, ne, l'⟩ := r.indep (fun a => algebraMap K R' (c a)) (by simp) (by simpa [_root_.funext_iff] using ne)
    exact ⟨d, ne, fun x => (l' x).trans (by simpa only [Algebra.smul_def] using! l fun a => i.toOpHom (x a))⟩
  exact ⟨τ, ρ, by simp [τ, u], h⟩

variable {f : X.Form} {s : σ → X.A} (r : IsRational K i) (tr : f.Transversal) (hh : X.VeryAmple f.deg) (hs : Submodule.span k (.range s) = X.deg (f.deg + f.deg))
  (D : (X.extend K).Double f.deg) [D.cover.IsSmooth] (ef : D.f = (X.extendMap K).ring f.val) (eQ : D.Q = ∑ a, var k K a • (X.extendMap K).ring (s a))

include r tr hh hs ef eQ in
theorem exists_lift_cover {φ : CorrespondenceSpace T X R} (z : pull ((Map.id T).prodMap (X.cutMap (.span {f.val}))) φ = 0) :
    ∃ (E : Ext K R') (ψ : CorrespondenceSpace (T.extend K) D.cover E), ∀ G a, 2 * map E.emb.alg (up K i G) ⬝ ψᵀ ⊚ odd E D ⊚ mult (pull D.proj (map E.emb.alg a)) ⊚ ψ =
      up K i G ⬝ (up K i φ)ᵀ ⊚ mult a ⊚ up K i φ := by
  have v := Variables.of_isFractionRing k K σ
  obtain ⟨L, _, _, _, _, u, v', ⟨F⟩⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra K L) (_ : IsScalarTower k K L) (u : Unit → L),
      Variables K u ∧ Nonempty (RatExt K L R') :=
    ⟨FractionRing (MvPolynomial Unit K), _, inferInstance, _, inferInstance, _, .of_isFractionRing K _ Unit, nonempty_ratExt _ _ _ Unit⟩
  obtain ⟨τ, ρ, hτ, fix, semi⟩ := exists_substitution σ r F.rational v'
  have above (V : Variety k) (τ : K →ₐ[k] L) : ∃ q, (V.extendMap K).comp q = V.extendMap L ∧ q.Ground (τ : K →+* L) :=
    (ground_extend K V).exists_ground _ (τ.comp_algebraMap ▸ ground_extend L V)
  obtain ⟨x₁, wx₁, (X₁ : x₁.Ground (algebraMap K L))⟩ := above X (IsScalarTower.toAlgHom k K L)
  obtain ⟨t₁, wt₁, (T₁ : t₁.Ground (algebraMap K L))⟩ := above T (IsScalarTower.toAlgHom k K L)
  obtain ⟨x₂, wx₂, X₂⟩ := above X τ
  obtain ⟨t₂, wt₂, T₂⟩ := above T τ
  have gT := ground_extend K T
  have gX := ground_extend K X
  have r₁ (a) : x₁.ring ((X.extendMap K).ring a) = (X.extendMap L).ring a := congr(($wx₁).ring a)
  have r₂ (a) : x₂.ring ((X.extendMap K).ring a) = (X.extendMap L).ring a := congr(($wx₂).ring a)
  obtain ⟨C, Cf, CQ⟩ := exists_double hs fun a => τ (var k K a)
  have := tr.isSmooth_cover hh hs (v.indep.map' τ.injective) C Cf CQ
  have := (tr.extend K).isSmooth
  obtain ⟨deg⟩ : Nonempty (Degeneration ((X.extendMap K).form f).val (x₁.comp C.proj) C.inv u) := by
    rw [Map.form_val, ← ef]
    exact nonempty_degeneration v' X₁ D C congr(($wx₁).deg f.deg) (by rw [ef, r₁, Cf])
      (by simp only [eQ, CQ, map_sum, X₁.induces.smul, r₁, hτ, Finset.smul_sum, mul_smul])
  obtain ⟨E, ψ, H⟩ := deg.exists_lift T₁ X₁ F.rational (pull_up (i := i) z)
  let _ := algebraAlong K (E.emb.toOpHom.comp ρ)
  let ε : R' →ₒ[K] E := ⟨E.emb.toOpHom.comp ρ, fun _ => rfl⟩
  have S (c) : OpHom.id E (algebraMap K E c) = algebraMap L E ((τ : K →+* L) c) := (congrArg E.emb.toOpHom (semi c)).trans (E.emb.commutes' _)
  obtain ⟨ψ, down⟩ := exists_descend S T₂ X₂ D C congr(($wx₂).deg f.deg) (by rw [ef, r₂, Cf])
    (by simp only [eQ, CQ, map_sum, X₂.induces.smul, r₂, RingHom.coe_coe]) ψ
  have same {V : Variety k} {V' : Variety K} {V'' : Variety L} [V.Projective] [V'.Projective] [V''.Projective] {e : Map V' V} {e₁ e₂ : Map V'' V'}
      (g : e.Ground (algebraMap k K)) (g₁ : e₁.Ground (algebraMap K L)) (g₂ : e₂.Ground (τ : K →+* L)) (w : e.comp e₁ = e.comp e₂) (x) :
      change e₂ (OpHom.id E).toRingHom (map ε.alg (change e i.toRingHom x)) = map E.emb.alg (change e₁ F.emb.toRingHom (change e i.toRingHom x)) := by
    have c := g.changes i.toRingHom (semilinear K i)
    rw [change_map (g₂.changes _ S), map_change (g₁.changes _ (semilinear L F.emb)), change_change c (g₂.changes _ S),
      change_change c (g₁.changes _ fun c => (congrArg E.emb.alg (semilinear L F.emb c)).trans (E.emb.commutes' _)), w]
    exact congrArg (fun φ : R →+* E => change (e.comp e₂) φ x) (RingHom.ext fun y => congrArg E.emb (fix y))
  have ww : (gT.prodMap gT).comp (T₁.prodMap T₁) = (gT.prodMap gT).comp (T₂.prodMap T₂) := by
    apply Map.prod_ext <;> simp only [map_assoc, Map.Ground.fst_prodMap, Map.Ground.snd_prodMap] <;>
      simp only [← map_assoc, Map.Ground.fst_prodMap, Map.Ground.snd_prodMap] <;> simp only [map_assoc, wt₁, wt₂]
  refine ⟨⟨ε⟩, ψ, fun G a => (denseRange_change v r).induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun a => ?_⟩
  rw [← H, ← same (gT.prod gT) (T₁.prod T₁) (T₂.prod T₂) ww, ← same gX X₁ X₂ (wx₁.trans wx₂.symm)]
  exact down ..

end GaussianCohomology.Spread
