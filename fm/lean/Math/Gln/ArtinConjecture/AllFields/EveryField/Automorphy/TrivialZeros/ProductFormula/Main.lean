import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.ProductFormula.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.TrivialZeroProductFormula
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix TensorProduct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {n : ℕ}
open Pat (OO)
open scoped MC JetLifting
variable {H : Type} [CommRing H]

theorem res_aux {σ : Type} (J : Ideal (Ser O σ)) (_ : IsCNL (_ ⧸ J)) : CharP (ResidueField (_ ⧸ J)) p ∧ IsAlgClosed (ResidueField (_ ⧸ J)) := JetLifting.residue_quot J

theorem pComplete [IsCNL H] [Algebra O H] {σ : Type} (g : Ser O σ →ₐ[O] H) (_ : IsLocalHom g) : PComplete p H := .of_mem (maximalIdeal H) (JetLifting.p_mem g)

theorem face_aux [IsCNL H] [Algebra O H] [PComplete p H] {E : Scal O} {R} (y : Tay E H R) [IsLocalHom y.pt] {T : D.K.Lev} (X : D.K.Lev) {a b c : MC.𝔸 H T.LevelClassGroup} {r : H} {U}
    (ur : IsUnit r) (uU : IsUnit U) (e : a = r • (MC.glob (wildLev D.K) T U * b * c)) {ψ : T.LevelClassGroup →* R} (ct : IsCont E.Λ ψ) {a' b' c'}
    (ha : meas a = a') (hb : meas b = b') (hc : meas c = c') : ∃ u, IsUnit u ∧
    let I := integ (y.f ∘ a'); let I₁ := integ (y.f ∘ b'); let I₂ := integ (y.f ∘ c')
    I ψ = u * (I₁ ψ * I₂ ψ) ∧ ∀ ξ : T.LevelClassGroup →ₜ* Multiplicative ℤ_[p], MC.Tame X.set ∅ ξ →
      let F g := padicIntHom p O (ξ g).toAdd • ψ g
      I F = u * (I₁ F * I₂ ψ + I₁ ψ * I₂ F) := by
  subst ha hb hc
  obtain rfl : a = MC.glob (wildLev D.K) T (r • U) * (b * c) := by
    rw [e, mul_assoc, ← smul_mul_assoc]; exact congrArg (· * _) (AlgHom.map_smul_of_tower _ _ _).symm
  have u : IsUnit (r • U) := by rw [Algebra.smul_def]; exact (ur.map _).mul uU
  obtain ⟨φ, hφ, -, -, d⟩ := y.exists_ev (p := p) ct
  refine ⟨_, (u.map (MC.glob (wildLev D.K) T)).map φ, by simp only [hφ, φ.map_mul], fun ξ t => ?_⟩
  obtain ⟨mul, z⟩ := d ξ
  have z := z (MC.glob (wildLev D.K) T (r • U)) fun V q h => (MC.supp_glob (wildLev_le T) _ V q h).imp fun g k =>
    ⟨iSup₂_le (a := ξ.toMonoidHom.ker) (fun w m => Subgroup.map_le_iff_le_comap.2 fun g => t.triv w (wildLev_le X m) g) k.1, k.2⟩
  dsimp only at mul z ⊢
  rw [mul, z, zero_mul, zero_add, mul, hφ, hφ]

variable {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] {𝔨 : MC.GlobalChoices₂ D.B} (X : Rat.Ctx W A) (𝔬 : MC.FieldChoices 𝔨 X.𝔱.𝔫)
  {k : Kind (OO W) D} (eX : k.X = 𝔬.X) [Algebra (OO W) H] {E : Scal (OO W)} {R : ArtinLocalAlgebra E.κ}
include eX

theorem line_le (τ : Line k S) : (Companions₂.zetaOfOperator 𝔬 k.dual).X ⊔ S ≤ τ.T' := by rw [zetaOfOperator_X, ← eX]; exact τ.le.le.trans τ.le'.le

theorem jet_aux (h : Tay E H R) (g : 𝕋 (OO W) D.K n →ₐ[OO W] H) (lh : IsLocalHom (h.pt.comp g)) (_ : IsCNL H) (int : g.toRingHom.IsIntegral) (dp : S.IsDeep) {θ}
    (ch : MC.IsOpChar (X.𝔱.fr n S) X.𝔱.𝔫 g.toRingHom θ) {I} (le : sols (OO W) n S ≤ I)
    (ov : ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : Algebra (OO W) R) (s : _ →ₐ[OO W] R) (f : H →+* R),
      IsLocalHom s ∧ I ≤ RingHom.ker s ∧ Function.Injective f ∧ f.comp g.toRingHom = s.toRingHom.comp (data (OO W) D.K n).toRingHom) (τ : Line k S) :
    letI μ := h.f ∘ θ ∘ X.letter n S (Companions₂.zetaOfOperator 𝔬 k.dual) τ.T'; letI Q := ((uT (OO W) D.K n).map (h.f.comp g)).Q τ.q
    IsMeas μ ∧ ∀ χ α, Line.IsSmall χ → Simple Q α → integ μ (τ.twist χ Q α) = 0 := by
  have := pComplete (p := p) g ⟨fun a u => lh.1 a (u.map h.pt)⟩
  have : IsLocalHom h.pt := ⟨(local_of_comp _ int h.pt.toRingHom ⟨lh.1⟩).1⟩
  obtain ⟨Θ, sy⟩ := exists_sys 𝔬 k.dual dp ch
  rw [← meas_eq X sy (line_le X 𝔬 eX τ), show ((uT (OO W) D.K n).map (h.f.comp g)).Q τ.q = _ from Summands₂.Q_map (h.f.toRingHom.comp g.toRingHom) _ _, ← Polynomial.map_map]
  refine ⟨h.isMeas _, fun χ α => integ_eq_zero τ h ?_⟩
  obtain ⟨B, _, _, _, s, f, l, ker, inj, e⟩ := ov
  have := pComplete (p := p) s l
  have := local_of_comp _ int f (e ▸ ⟨(JetLifting.local_comp s (data _ D.K n)).1⟩)
  obtain ⟨x, -, hx⟩ := exists_rep s (le.trans ker)
  rw [← e] at hx
  obtain ⟨y, hy, d⟩ := down_eq 𝔬 k dp (ch.map f) (sy.map f) hx
  exact dvd_of_euler τ f inj hy ((Polynomial.map_map ..).trans (hx _)) ((Iwasawa.push_mapCoeff ..).symm.trans (d τ.T (eX ▸ τ.le.le) _ τ.le'.le))

theorem exists_sysAt [IsCNL H] [PComplete p H] (a : MC.Simple (X.𝔱.fr n S) X.𝔱.𝔫 (hecke (sheet X.𝔜 S n))) {h : NormalisedHeckeRing X.𝔜 S n →ₐ[OO W] H} {x} (ab : Above h x)
    [IsLocalHom x] (f) : ∃ Θ, SysAt S X.𝔜 (Companions₂.zetaOfOperator 𝔬 k.dual) x Θ ∧ ∀ T ≥ k.X ⊔ S, meas (Θ T) = h ∘ (X.zeta (Companions₂.zetaOfOperator 𝔬 k.dual) k f).ord S n T := by
  obtain ⟨Θ, sy⟩ := exists_sys 𝔬 k.dual a.deep (isOpChar a h.toRingHom (by rw [above_comp ab]; exact ⟨(JetLifting.local_comp x (plainDataHom _ D n)).1⟩))
  exact ⟨Θ, ⟨h, ab, sy⟩, fun T l => meas_eq X sy (by rwa [zetaOfOperator_X, ← eX])⟩

theorem isProd [MC.OverWitt p W] (inp : MC.Inputs) (un : X.B.Under X.𝔜) (f) : ∀ᶠ S in high A, (X.zeta (Companions₂.zetaOfOperator 𝔬 k.dual) k f).IsProd S := by
  have F := Set.finite_Iio (3 * D.N)
  filter_upwards [F.eventually_all.2 fun n _ => simple inp un n, F.eventually_all.2 fun n _ => (X.𝔜.base 0 n).eventually_isUnobstructed.filter_mono (inf_le_left : high A ≤ _),
    F.eventually_all.2 fun n lt => F.eventually_all.2 fun a _ => F.eventually_all.2 fun b _ => eventually_imp_distrib_left.2 (product (a := a) (b := b) inp un lt 𝔬 k.dual)] with S si U P
  have J {E : Scal (OO W)} {R n} (τ : Line k S) (h : Tay E (NormalisedHeckeRing X.𝔜 S n) R) (lt : n < 3 * D.N) (l) :=
    haveI a := si n lt (X.𝔱.fr n S) X.𝔱.𝔫
    haveI s := (U n lt).at_of_std (std ∅)
    haveI := ((U n lt).nice s).prime; haveI := (U n lt).isCompleteNoetherianLocal_locus s; haveI := (norm a).normalisationCompleteNoetherianLocal.isLocalRing
    jet_aux X 𝔬 eX h (Algebra.algHom _ (𝕋 (OO W) D.K n) _) l (norm a).normalisationCompleteNoetherianLocal integralClosure.isIntegral a.deep (isOpChar a (.id _) (norm a).loc)
      (le_sup_left.trans ((U n lt).nice s).ge) (exists_over (sheet X.𝔜 S n) (res_aux (p := p) _ ((U n lt).isCompleteNoetherianLocal_locus s)) _) τ
  refine ⟨fun n lt j => ((U n lt).t_mem ((U n lt).at_of_std (std _)) j).2 rfl, fun τ h lt _ l => (J τ h lt l).1, fun τ h lt _ l => (J τ h lt l).2, ?_⟩
  clear J
  rintro E R n τ c _ _ _ lt - - ⟨B, _, _, _, x, y, h, h₁, h₂, fin, l, ker, a, a₁, a₂, rfl, rfl, rfl⟩ ψ ct
  have := (U n lt).isCompleteNoetherianLocal_locus ((U n lt).at_of_std (std {c.edge}))
  obtain ⟨_, lx⟩ : IsCNL B ∧ IsLocalHom x.toRingHom := by
    have : IsCNL (_ ⧸ plainSolutionIdeal (OO W) (0 : Exp Empty n) D.K.G S) := JetLifting.std_zero_G.isCNL_quotient_plainSolutionIdeal₂
    exact isCNL_and_isLocalHom_of_finite (plainSolutionIdeal (OO W) (0 : Exp Empty n) D.K.G S) x.toRingHom fin (le_sup_left.trans ((conditionSolutionIdeal_le (U n lt) _).trans ker.ge))
  have lx : IsLocalHom x := ⟨lx.1⟩
  have := pComplete (p := p) x lx
  have : IsLocalHom y.pt := ⟨(local_of_comp x.toRingHom (RingHom.Finite.to_isIntegral fin) y.pt.toRingHom ⟨l.1⟩).1⟩
  have sum := c.sum
  have l₁ : c.k < 3 * D.N := by omega
  have l₂ : c.k' < 3 * D.N := by omega
  obtain ⟨Θ, s, e⟩ := exists_sysAt X 𝔬 eX (si _ lt _ _) a f
  obtain ⟨Θ₁, s₁, e₁⟩ := exists_sysAt X 𝔬 eX (si _ l₁ _ _) a₁ f
  obtain ⟨Θ₂, s₂, e₂⟩ := exists_sysAt X 𝔬 eX (si _ l₂ _ _) a₂ f
  let w := (MC.const W B).comp (algebraMap (L.Op.Witt p) W)
  have : IsLocalHom w := letI := w.toAlgebra; inferInstanceAs (IsLocalHom (algebraMap (L.Op.Witt p) B))
  have le : k.X ⊔ S ≤ τ.T' := τ.le.le.trans τ.le'.le
  obtain ⟨r, V, uV, eq⟩ : ∃ (r : (L.Op.Witt p)ˣ) (V : _), IsUnit V ∧ Θ τ.T' = w r • (MC.glob (wildLev D.K) τ.T' V * Θ₁ τ.T' * Θ₂ τ.T') := by
    obtain ⟨i, j, _ | _, sum⟩ := c
    · simp only [mul_right_comm _ (Θ₁ _)]
      exact (P n lt j l₂ i l₁ (by omega)).imp fun _ P => ⟨_, isUnit_faceUnit 𝔬 w j i _ _, P B w x _ _ _ rfl lx ker.ge s s₂ s₁ _ (eX ▸ le)⟩
    · exact (P n lt i l₁ j l₂ sum).imp fun _ P => ⟨_, isUnit_faceUnit 𝔬 w i j _ _, P B w x _ _ _ rfl lx ker.ge s s₁ s₂ _ (eX ▸ le)⟩
  exact face_aux y k.X (r.isUnit.map w) uV eq ct (e _ le) (e₁ _ le) (e₂ _ le)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.TrivialZeroProductFormula
