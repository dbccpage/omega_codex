import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.PatchedIdentity
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.RigidityAlgebra
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.RankOneEigenform
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.BoundaryValueLift
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.ScalarCancellation
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.CentralCharacter
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.CharacterDensity
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.MassDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open CategoryTheory IsLocalRing Gal RankInduction₂ RankInduction₂.Purity₃ Filter
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open Sh (Oper TruncatedStageRing)
open ArtinAllFields.Cx (Af IsClassFn)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] [CommRing R] {D : Setting p} {n b : ℕ}
  {S : D.K.Lev} {𝔱 : ComplexChoices W D}

theorem padic_inj {k : Type} [Field k] [CharZero k] (f : ℤ_[p] →+* k) : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x z => by_contra fun n => by
  rw [PadicInt.unitCoeff_spec n, f.map_mul, f.map_pow, map_natCast] at z
  exact mul_ne_zero ((Units.isUnit _).map f).ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.Prime.ne_zero Fact.out))) z

theorem op_smul {B : ℕ → Type} [∀ j, CommRing (B j)] (𝔫 : Sh.Num D.K) (x : Sh.StageRingProduct B →+* R) (V) (a : Sh.StageRingProduct B) (T : 𝔫.Ops n S B) :
    (𝔫.op x ⊥ fun i => a i • T i).app V = x a • (𝔫.op x ⊥ T).app V := by
  rw [show 𝔫.op x ⊥ (fun i => a i • T i) = x a • 𝔫.op x ⊥ T from Sh.patchOp_smul .., NatTrans.app_smul]

theorem words_aux {O : Type*} {T L : Type} [Ring O] [CommRing T] {Y : ArtinAllFields.OperatorCalculus.Cx R} (j) {o : O → (Y ⟶ Y)} (hom : ∃ f : O →+* End Y, ⇑f = o) (un : IsUnit (p : R)) {c : ℕ} {f}
    (N : Submonoid (Bool → O)) (Z Z' : O) (h : ∀ G ∈ N, ArtinAllFields.OperatorCalculus.Htpy (o (p ^ c • (Z * G false * Z'))) (f ≫ o (Z' * G true))) (g : T →+* R) (ρ : L → O) (u : L → T)
    (H : O → Module.End R (Y.homology j)) (e : ∀ x, H x = (HomologicalComplex.homologyMap (o x) j).hom)
    (sp : ∀ l, H (ρ l) ∈ Submodule.span R (H '' {x | ∃ G ∈ N, ∀ e, o (G e) = cond e (g (u l)) 1 • o x})) :
    ∃ f, ∀ x, H Z * ev g (fun l => H (ρ l)) x * H Z' = H Z' * ev g (fun l => H (ρ l)) (scaled u x) * f := by
  obtain ⟨o, rfl⟩ := hom
  obtain rfl : H = (onH Y j).toRingHom.comp o := funext e
  obtain ⟨r, i⟩ := (un.pow c).exists_left_inv
  refine ⟨r • onH Y j f, on_words _ N (fun G m => ?_) g fun l => Submodule.span_mono (Set.image_mono ?_) (sp l)⟩
  · have : onH Y j (o (p ^ c • (Z * G false * Z'))) = onH Y j (o (Z' * G true)) * onH Y j f :=
      (congrArg ModuleCat.Hom.hom ((h G m).some.homologyMap_eq j)).trans ((onH Y j).toRingHom.map_mul (o (Z' * G true)) (End.of f))
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul R] at this
    simpa [smul_smul, i, -End.mul_def] using congrArg (r • ·) this
  · exact fun x ⟨G, m, k⟩ => ⟨G, m, fun e => (congrArg (onH Y j) (k e)).trans (_root_.map_smul (onH Y j) _ (o x))⟩

theorem test_aux {T L I C B : Type} [CommRing T] [Ring B] [Algebra R B] [IsLocalRing R] {g : T →+* R} {φ : Pol T L →ₛₗ[g] R} {ρ : L → B} {M θ} (h : Link φ (ev g ρ) M θ)
    (ℓ : I → L) (m : I → B) (e : ∀ c, ρ (ℓ c) = m c) (u : L → T) (inj : ∀ l, M.g (u l) = 1 → u l = 1) (ne : ∀ l, ∃ l', u l' = u l ∧ θ l' ≠ 0) (c) (hc : ∀ i, u (ℓ i) = c)
    (Z : C → ℕ → B) (w : ∀ χ, ∃ f, ∀ x, Z χ 0 * ev g ρ x * Z χ 1 = Z χ 1 * ev g ρ (scaled u x) * f) (z : C → ℕ → I →₀ T)
    (hz : ∀ χ k, ((z χ k).sum fun c a => g a • m c) = Z χ k) (t : Module.Dual M.k (Module.End M.k M.V)) :
    let v (F : I → M.k) (z : I →₀ T) := z.sum fun c a => M.g a * F c
    (∀ y : I →₀ T, (y.sum fun c a => g a • m c) = 0 → v (t ∘ M.ρ ∘ ℓ) y = 0 ∧ v (θ ∘ ℓ) y = 0) ∧
      ∀ χ, v (θ ∘ ℓ) (z χ 0) ≠ 0 → v (θ ∘ ℓ) (z χ 1) ≠ 0 → v (θ ∘ ℓ) (z χ 0) * v (t ∘ M.ρ ∘ ℓ) (z χ 1) = v (θ ∘ ℓ) (z χ 1) * v (t ∘ M.ρ ∘ ℓ) (z χ 0) := by
  intro v
  have this (y : I →₀ T) : ∃ P, (y.sum fun c a => g a • m c) = ev g ρ P ∧ v (θ ∘ ℓ) y = ev M.g θ P ∧ v (t ∘ M.ρ ∘ ℓ) y = t (ev M.g M.ρ P) ∧ scaled u P = c • P :=
    ⟨y.sum fun c a => a • TowerConstituents.X T (ℓ c), by simp [v, scaled, map_finsuppSum, CompressionRigidity.ev_smul, e, hc, Finsupp.smul_sum, smul_comm c]⟩
  choose P e₁ e₂ e₃ e₄ using this
  simp only [← hz, e₁, e₂, e₃] at w ⊢
  refine ⟨fun y k => by simp [h.zero k], fun χ a b => ?_⟩
  simpa using congrArg t (h.rigid b (swap_eq _ (fun _ k => (h.zero k).2) inj ne (e₄ _) a b (w χ).choose_spec))

theorem isRigid_dual {k V : Type} [Field k] [AddCommGroup V] [Module k V] {Z : _ → V} {F : _ → k} (h : ∀ t : Module.Dual k V, LinkedModules.IsRigid S (t ∘ Z) F) : LinkedModules.IsRigid S Z F :=
  fun U a ω c g => (Module.forall_dual_apply_eq_zero_iff k _).1 fun t => by
    rw [map_finsum t (Set.toFinite _), ← h t U a ω c g]; simp only [map_zsmul, LinearMap.map_smul, Function.comp_apply]

seal Sh.Num.cx Sh.Num.op Sh.Num.sharp
set_option maxHeartbeats 600000
variable (𝔷 : ZetaOperatorFamily 𝔱) (dp : S.IsDeep) (hS : S.Large) (hb : b + 2 * D.b ≤ n) (g : 𝕋 (OO W) D.K n →+* R) (un : IsUnit (p : R))

variable (𝔱 n S) in
def cst : ℤ_[p] →+* 𝕋 (OO W) D.K n := (𝔱.fr n S).x.comp (RingHom.pi fun _ => algebraMap _ _)

include dp hS hb un

theorem words (s) : ∃ u : 𝔷.Kind → ℤ_[p], ∀ χ : Chr n S 𝔱, ∃ f, ∀ x,
    onTop b g (χ.Z 𝔷 s 0) * ev g (fun l => onTop b g ((𝔷.zetaAlphabet true S).op n l)) x * onTop b g (χ.Z 𝔷 s 1) =
      onTop b g (χ.Z 𝔷 s 1) * ev g (fun l => onTop b g ((𝔷.zetaAlphabet true S).op n l)) (scaled (fun l => cst n S 𝔱 (u l.1.1)) x) * f := by
  choose u li using exists_lifts 𝔷 dp n s
  refine ⟨u, fun χ => ?_⟩
  obtain ⟨σ, is⟩ := exists_scal dp hS s χ
  obtain ⟨c, f, N, mem, H⟩ := patched (R := TruncatedStageRing (𝔱.fr n S).Λ) 𝔱.𝔫 ((𝔱.𝔫.sharp (𝔱.fr n S).y.st).obj (𝔱.crit n b S)) dp hS (fun j => ((InductionComplexes.frame_datum_valid_of_isDeep (𝔱.fr n S) dp).ring j).nil) (InductionComplexes.frame_ae (𝔱.fr n S) g)
    (𝔱.𝔫.kr 𝔷.𝒪) s χ.st χ.cls (exists_cen 𝔱 dp hb)
  refine words_aux _ ((𝔱.fr n S).exists_opHom (𝔱.crit n b S) g) un (c := c) (f := f) N (χ.Z 𝔷 s 0) (χ.Z 𝔷 s 1) H g ((𝔷.zetaAlphabet true S).op n) _ (onTop b g) (fun _ => rfl) fun l => ?_
  refine mem_span 𝔷 dp hS hb σ l.2 g un _ fun U a k => ?_
  obtain ⟨G, t, h⟩ := li l.1.1 χ σ is ⟨l.1.2.S, U, a, k⟩ l.2.le
  refine ⟨G, ⟨_, mem G (fun e i => algebraMap ℤ_[p] _ (cond e (u l.1.1) 1)) h, fun e => ?_⟩, t⟩
  rw [show cond e (g (cst n S 𝔱 (u l.1.1))) 1 = g (cst n S 𝔱 (cond e (u l.1.1) 1)) by cases e; exacts [(g.comp (cst n S 𝔱)).map_one.symm, rfl]]
  exact op_smul 𝔱.𝔫 (g.comp (𝔱.fr n S).x) _ _ G

theorem isRigid [IsLocalRing R] {φ : _ →ₛₗ[g] R} {M θ} (h : Link φ (ev g fun l => onTop b g ((𝔷.zetaAlphabet true S).op n l)) M θ)
    (ne : ∀ l : (𝔷.zetaAlphabet true S).L, ∃ l' : (𝔷.zetaAlphabet true S).L, l'.1.1 = l.1.1 ∧ θ l' ≠ 0) {ℓ} (ms : LinkedModules.IsMass (𝔷 := 𝔷) (S := S) ℓ) (s) : LinkedModules.IsRigid S (M.ρ ∘ ℓ s) (θ ∘ ℓ s) := by
  obtain ⟨u, w⟩ := words 𝔷 dp hS hb g un s
  obtain ⟨z, hz, H⟩ := exists_test 𝔷 dp hb g un s
  exact isRigid_dual fun t => (test_aux h (ℓ s) (fun c => onTop b g (𝔷.op n S ((none, s), ⟨S, c.1, c.2, 0⟩))) (fun c => congrArg (fun l => onTop b g (𝔷.op n S l)) (ms s c))
    (fun l => cst n S 𝔱 (u l.1.1)) (fun l e => by rw [(map_eq_one_iff _ (padic_inj (M.g.comp (cst n S 𝔱)))).1 e, RingHom.map_one])
    (fun l => (ne l).imp fun _ => .imp_left (congrArg fun κ => cst n S 𝔱 (u κ))) (cst n S 𝔱 (u (none, s))) (fun c => by rw [ms s c])
    (fun (χ : Chr n S 𝔱) k => onTop b g (χ.Z 𝔷 s k)) w z hz t).elim (H M.k M.g _ _)

end ArtinAllFields.EF.Rat.CompressionRigidity
