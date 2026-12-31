import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Measure
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.FormDivisibilityDefs
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.CoefficientMeasures
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.LeibnizRule
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.SummandMaps
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.Neighbourhoods
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open scoped Classical TensorProduct
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b b' m : ℕ} {S T : D.K.Lev} {X : Ctx W A}
  {𝔭 J : Ideal (PlainUniversalRingEmpty (OO W) D n)}
open LocalAtP.NearRatio (xQ xQ_eq_map_dat_Q)
variable {Q : Type} [CommRing Q] [Nontrivial Q] {E : LocalAtP.Scal (OO W)} {R : ArtinLocalAlgebra E.κ}

theorem lift_ker {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {π : A →+* B} (s : Function.Surjective π) (x : A →+* C) (l : RingHom.ker π ≤ RingHom.ker x) :
    ∃ j : B →+* C, j.comp π = x ∧ (IsLocalHom x → IsLocalHom j) := by
  obtain ⟨j, rfl⟩ : ∃ j : B →+* C, j.comp π = x := ⟨π.liftOfSurjective s ⟨x, l⟩, π.liftOfRightInverse_comp ..⟩
  exact ⟨j, rfl, fun h => ⟨s.forall.2 fun a u => (h.1 a u).map π⟩⟩

theorem still_Q {B C : Type} [CommRing B] [CommRing C] (P : Pl D Empty n B) (f : B → C) (q) : ((still P).map f).dat.Q q = (P.map f).dat.Q q := by rw [Summands₂.Q_dat, Summands₂.Q_dat]; rfl

theorem half_dvd {O B : Type} [CommRing O] [IsScal p O] [CommRing B] [Nontrivial B] [Algebra O B] (x : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] B) (t : x ((uP O D Empty _).t ⟨n, by omega⟩) = 0) (q) :
    xQ q (x.comp (if b' = b then subSolutionHom _ D _ 0 n else (subSolutionHom _ D _ 0 n).comp (noW O D n))) ∣ xQ q x := by
  have : xQ q (x.comp (subSolutionHom _ D _ 0 n)) ∣ xQ q x := ⟨_, LocalAtP.NearRatio.xQ_eq_mul_of_edge_eq_zero q (.half n true) x fun j e => by rwa [show j = ⟨n, by omega⟩ from Fin.ext e]⟩
  split_ifs
  · exact this
  rwa [← AlgHom.comp_assoc, xQ_eq_map_dat_Q, JetLifting.map_comp, map_forgetW, still_Q, ← xQ_eq_map_dat_Q]

theorem ratio_dvd {O : Type} [CommRing O] [IsScal p O] {E : LocalAtP.Scal O} {R : ArtinLocalAlgebra E.κ} {k : Kind O D} (τ : Line k S) {χ : τ.T.LevelClassGroup →* Oˣ} {α : E.Λ} (sm : Line.IsSmall χ)
    {P P' : Polynomial R} (s : LocalAtP.Simple P α) (s' : LocalAtP.Simple P' α) (d : P' ∣ P) {θ : Meas R τ.T'.LevelClassGroup} {r}
    (h : IsUnit (τ.der χ θ P' α τ.lam) → τ.ratio χ θ P' α = r) : IsUnit (τ.der χ θ P α τ.lam) → τ.ratio χ θ P α = r := by
  obtain ⟨a, b, c, e⟩ := (τ.twist_eq_iff sm s' _).1 rfl
  have e := (τ.twist_eq_iff sm s _).2 ⟨a, b, c.dvd d, e⟩
  unfold Line.ratio Line.der at h ⊢
  rwa [e]

theorem exists_image (x : PlainUniversalRingEmpty (OO W) D n →+* Q) (l : plainSolutionIdeal _ 0 D.K.G S ≤ RingHom.ker x) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra (OO W) B) (_ : IsCNL B) (_ : PComplete p B)
    (π : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] B) (j : B →+* Q), IsLocalHom π ∧ Function.Surjective π.toRingHom ∧ Function.Injective j ∧ j.comp π.toRingHom = x ∧
    ∀ {E : LocalAtP.Scal (OO W)} {R} (z : Tay E _ R), IsLocalHom z.pt → RingHom.ker x ≤ z.ker → ∃ y : Tay E B R, IsLocalHom y.pt ∧ y.comp π = z := by
  obtain ⟨B, _, _, _, π, i, s, hp, k, jet⟩ := JetComparison.factor (p := p) ((RealPair.std_zero_K_G (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := OO W) (S := S)) l (RingHom.ker_ne_top x)
  obtain ⟨j, e, -⟩ := lift_ker (π := π.toRingHom) s x k.le
  exact ⟨B, _, _, ‹_›, .of_mem _ hp, π, j, i, s, (injective_iff_map_eq_zero _).2 (s.forall.2 fun a z => k.ge (by rw [← e]; exact z)), e, jet⟩

structure Coef (J : Ideal (PlainUniversalRingEmpty (OO W) D n)) (a : X.OperatorForm n S) : Prop where
  ge : plainSolutionIdeal _ 0 D.K.G S ≤ J
  ex : ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (y : PlainUniversalRingEmpty (OO W) D n →+* R) (t : Purity₃.Test) (b : ℕ) (val : _), RingHom.ker y = J ∧ IsUnit (p : R) ∧
    (X.𝔱.fr n S).Has (t.tower n b S X.𝔱) (y.comp (plainDataHom _ D n).toRingHom) val ∧ ∀ T ∈ X.Z n S, y (a T) = y (a 1) * val T

theorem coef_form (ok : X.Ok) (s : IsSeg D 0 n b) : ∀ᶠ S in high A, ∀ m > 0, ∀ a : X.OperatorForm n S, X.FormAt b m (X.B.P 0 n b S) a → Coef (X.C n b m S) a := by
  filter_upwards [ok.form_comp s, ok.smooth s] with S c ⟨sm, _⟩ m pos a f
  obtain ⟨γ, h⟩ := c m pos a f
  obtain ⟨_, _, o⟩ := γ.comp.on
  refine ⟨JetComparison.plainSolutionIdeal_le_onC.trans (le_sat (γ.pt ▸ Ideal.IsPrime.comap _)), γ.R, _, inferInstance, γ.x, .crit, b, γ.val, γ.ker, by_contra fun u => sm.char ?_, o.has,
    fun T m => (h T (JetComparison.mem_polys m)).1⟩
  have := sm.reg.le (γ.pt.le (x := p) (by rw [Ideal.mem_comap, map_natCast]; exact u))
  rwa [Ideal.mem_comap, map_natCast] at this

variable [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : Purity₃.ZetaOperatorFamily X.𝔱} {κ : 𝔷.Kind} {ζ : MC.OperatorMeasure X.𝔱.𝔫} {k : Kind (OO W) D} (M : IsZetaOperatorOfKind 𝔷 κ ζ k) (dp : S.IsDeep) {a a₀ : X.OperatorForm n S}
include M dp

theorem IsZetaOperatorOfKind.mem (l : 𝔷.X κ ⊔ S ≤ T) (r : 𝔷.Reg S κ T ⊥) (c) : coef n S 𝔷 κ T c ∈ X.Z n S := by
  rw [M.alph]; exact ⟨⟨(κ, ⟨T, c.1, c.2.1, c.2.2⟩), l, fun _ => ⟨⊥, .head _, bot_le, r⟩, fun _ => Purity₃.ZetaOperatorFamily.isLetter dp l⟩, rfl⟩

theorem IsZetaOperatorOfKind.exists_meas (l : 𝔷.X κ ⊔ S ≤ T) (r : 𝔷.Reg S κ T ⊥) (c : Coef J a) {B : Type} [CommRing B] [IsCNL B] (x : PlainUniversalRingEmpty (OO W) D n →+* B) (loc : IsLocalHom x)
    (le : J ≤ RingHom.ker x) : ∃ μ : MC.𝔸 B T.LevelClassGroup, meas μ = x ∘ a ∘ coef n S 𝔷 κ T := by
  obtain ⟨ge, R, _, _, y, t, b, val, rfl, un, has, e⟩ := c
  obtain ⟨B₀, _, _, _, _, π, j, _, s, inj, rfl, -⟩ := exists_image y ge
  rw [RingHom.comp_assoc] at has
  have : IsLocalHom (π.toRingHom.comp (plainDataHom _ D n).toRingHom) := ⟨(RankInduction₂.Rep.local_comp π (plainDataHom _ D n)).1⟩
  obtain ⟨μ, h⟩ := has_meas dp inj un has l (a := π ∘ a ∘ coef n S 𝔷 κ T) fun c => e _ (M.mem dp l r c)
  obtain ⟨φ, rfl, i⟩ := lift_ker s x ((RingHom.ker_comp_of_injective _ inj).ge.trans le)
  have := i loc
  exact ⟨MC.measureRingMap φ μ, funext fun c => (MC.Th.coeff_measureRingMap_eq_map φ μ _ _ _).trans (congrArg φ (congrFun h c))⟩

theorem IsZetaOperatorOfKind.ratio_eq {n'} {a' : X.OperatorForm n' S} {J'} (τ : Line k S) (r : 𝔷.Reg S κ τ.T' ⊥) (c₀ : Coef J a₀) (c' : Coef J' a') {x : PlainUniversalRingEmpty (OO W) D n' →+* Q}
    (ι : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] PlainUniversalRingEmpty (OO W) D n') (ge : ∀ r ∈ J, x (ι r) = 0) (ge' : J' ≤ RingHom.ker x) (dv : Factor 𝔷 x (ι ∘ a₀) a') (z : Tay E _ R) (loc : IsLocalHom z.pt)
    (le : RingHom.ker x ≤ z.ker) {χ α} (sm : Line.IsSmall χ) {P} (hP : P = xQ τ.q (z.f.comp ι)) (si : LocalAtP.Simple P α) (u : IsUnit (z.f (ι (a₀ 1)))) (u' : IsUnit (z.f (a' 1))) :
    letI θ := Ctx.value a₀ (z.comp ι) ∘ coef n S 𝔷 κ τ.T'; letI θ' := Ctx.value a' z ∘ coef n' S 𝔷 κ τ.T'
    IsUnit (τ.der χ θ' P α τ.lam) → IsUnit (τ.der χ θ P α τ.lam) → τ.ratio χ θ' P α = τ.ratio χ θ P α := by
  have l : 𝔷.X κ ⊔ S ≤ τ.T := M.lev ▸ τ.le.1
  have l' := l.trans τ.le'.1
  obtain ⟨B, _, _, _, _, π, j, lπ, -, inj, ex, jet⟩ := exists_image x (c'.ge.trans ge')
  obtain ⟨z, _, rfl⟩ := jet z loc le
  have ge (r) (h : r ∈ J) : π (ι r) = 0 := (map_eq_zero_iff j inj).1 ((RingHom.congr_fun ex _).trans (ge r h))
  have lι : IsLocalHom (π.comp ι).toRingHom := ⟨(RankInduction₂.Rep.local_comp π ι).1⟩
  obtain ⟨μ, h⟩ := M.exists_meas dp l' r c₀ _ lι ge
  obtain ⟨μ', h'⟩ := M.exists_meas dp l' r c' π.toRingHom ⟨lπ.1⟩ (by rwa [← RingHom.ker_comp_of_injective _ inj, ex])
  obtain ⟨R₀, _, _, y, t, b, val, rfl, un, has, e⟩ := c₀.ex
  obtain ⟨B₀, _, _, _, _, π₀, j₀, l₀, s, inj₀, rfl, -⟩ := exists_image y c₀.ge
  have k₀ := RingHom.ker_comp_of_injective π₀.toRingHom inj₀
  obtain ⟨μ₀, h₀⟩ := M.exists_meas dp l' r c₀ π₀.toRingHom ⟨l₀.1⟩ k₀.le
  have lg := RankInduction₂.Rep.local_comp π₀ (plainDataHom _ D n)
  have : IsLocalHom (π₀.toRingHom.comp (plainDataHom _ D n).toRingHom) := ⟨lg.1⟩
  rw [RingHom.comp_assoc] at has
  have nm := has_norm dp inj₀ un has l M.curve τ.le'.1 τ.le' τ.new (μ := μ₀) fun c => (congrArg j₀ (congrFun h₀ c)).trans (e _ (M.mem dp l' r c))
  rw [M.dual] at nm
  obtain ⟨φ, _, eφ⟩ : ∃ φ : B₀ →ₐ[OO W] B, IsLocalHom φ ∧ ∀ r, φ (π₀ r) = π (ι r) := by
    obtain ⟨φ, e, i⟩ := lift_ker s (π.comp ι).toRingHom (k₀.ge.trans ge)
    exact ⟨⟨φ, fun c => by simpa using RingHom.congr_fun e (algebraMap _ _ c)⟩, ⟨(i lι).1⟩, RingHom.congr_fun e⟩
  have key := minor τ sm τ.le'.1 (π₀.comp (plainDataHom _ D n)) φ inj₀ inj nm (by rw [h, h₀]; exact funext fun _ => (eφ _).symm)
    (dv B π.toRingHom j ⟨lπ.1⟩ inj ex κ _ l' r μ μ' h h') z
    (hP.trans (LocalAtP.NearRatio.map_tQ_eq τ.q (f := .id (OO W) (𝕋 (OO W) D.K n)) _ fun r => congrArg z.f (eφ _)).symm) si
  rw [show Ctx.value a₀ ((z.comp π).comp ι) ∘ coef n S 𝔷 κ τ.T' = Ring.inverse ((z.comp π).f (ι (a₀ 1))) • z.f ∘ meas μ by rw [h]; exact funext fun _ => mul_comm _ _,
    show Ctx.value a' (z.comp π) ∘ coef n' S 𝔷 κ τ.T' = Ring.inverse ((z.comp π).f (a' 1)) • z.f ∘ meas μ' by rw [h']; exact funext fun _ => mul_comm _ _]
  obtain ⟨v, -, hv⟩ := JetComparison.like_smul sm (z.isMeas μ) si u.ringInverse
  obtain ⟨v', -, hv'⟩ := JetComparison.like_smul sm (z.isMeas μ') si u'.ringInverse
  simp only [Line.ratio, hv, hv']
  exact fun a b => (JetComparison.minor_iff a b).2 key

theorem IsZetaOperatorOfKind.face (reg : ∀ T, k.X ⊔ S ≤ T → Prim k T → 𝔷.Reg S κ T ⊥) {a' : X.OperatorForm (n + n + 1) S} (q : (X.B.Z 0 n b S).IsPrime)
    (sub : (X.B.Z 0 n b S).comap (subSolutionHom _ D _ 0 n) = X.B.P 0 n b S) (fair : Rat.Near (X.B.P 0 n b S) fun _ z => JetComparison.AdmissibleNeighbourhood ζ k b m a z)
    (obj77 : Rat.Near (X.B.Z 0 n b S) fun _ z => JetComparison.AdmissibleNeighbourhood ζ k b' m a' z) (c₀ : Coef J a₀) {J'} (c' : Coef J' a') {x : PlainUniversalRingEmpty (OO W) D (n + n + 1) →+* Q} {ι}
    (hι : (if b' = b then subSolutionHom _ D _ 0 n else (subSolutionHom _ D _ 0 n).comp (noW (OO W) D n)) = ι) (ge : ∀ r ∈ J, x (ι r) = 0) (ge' : J' ≤ RingHom.ker x) (dv : Factor 𝔷 x (ι ∘ a₀) a')
    (cut : ∃ f ∉ overK (X.B.Z 0 n b S), ∀ r, x r = 0 → f * r ∈ onC X.V S m _ b' ⊔ .span {(uP _ D Empty (n + n + 1)).t ⟨n, by omega⟩})
    (one : ι (a₀ 1) ∉ overK (X.B.Z 0 n b S))
    (same : ∃ f ∉ overK (X.B.P 0 n b S), ∀ T ∈ X.Z n S, f * (a T * a₀ 1 - a₀ T * a 1) ∈ onC X.V S m n b ⊔ RingHom.ker ι) : X.Face b m ζ k b' a a' := by
  obtain ⟨f, hf, cut⟩ := cut
  obtain ⟨g, hg, same⟩ := same
  refine JetComparison.near_mono (JetComparison.near_and q obj77 (JetComparison.near_and q (JetComparison.near_comap _ sub fair) (JetComparison.near_and q (JetComparison.near_ne hf) (JetComparison.near_and q (JetComparison.near_ne one)
    (JetComparison.near_comap _ sub (JetComparison.near_ne hg)))))) ?_
  rintro E z loc - ⟨F', F, hf, one, hg⟩ τ χ α pr sm fit root R u ⟨pt, on⟩ t live y hy on'
  obtain rfl : y = u.comp ι := by rw [hy, ← hι]; split_ifs <;> rfl
  have r := reg _ (τ.le.trans τ.le').1 pr
  have G' := F'.good pr sm fit
  have : IsLocalHom (Lo.cj E.pt z).pt := loc
  have G := F.good pr sm (Line.Γ_sub sm (x := Lo.cj E.pt z) (le_sup_left.trans (F'.flag.trans (Lo.ker_le_cj_ker z))) fit ⟨n, by omega⟩ (Lo.ker_le_cj_ker z (by
    have := JetComparison.pt_zero u t
    rwa [pt, AlgHom.comp_apply, JetLifting.f_t JetLifting.map_toK_eq_plain] at this)) root).1
  have pt' : (u.comp ι).pt = (z.comp (subSolutionHom _ D _ 0 n)).comp (toK _ D Empty n) := by
    have e : u.pt.comp (subSolutionHom _ D _ 0 n) = (z.comp (subSolutionHom _ D _ 0 n)).comp (toK _ D Empty n) := by
      rw [pt, AlgHom.comp_assoc, LocalAtP.NearRatio.toK_comp_subSolutionHom (by omega), AlgHom.comp_assoc]
    rw [Tay.comp_pt, ← hι]
    split_ifs
    · exact e
    rw [← AlgHom.comp_assoc, e]
    have w : toK (OO W) D Empty n (uP _ D Empty n).w = (uP _ D Empty n).w := congrArg (·.w) (JetLifting.map_toK_eq_plain (O := OO W) (D := D) (n := n))
    exact JetComparison.comp_forgetW_eq_self G.loc (by rw [AlgHom.comp_apply, w]; exact F.flag (Ideal.mem_sup_right (Ideal.subset_span .w)))
  have su := (G.sure pt' on').1
  have dvd := half_dvd (b := b) (b' := b') u.f t τ.q
  rw [hι, xQ_eq_map_dat_Q, xQ_eq_map_dat_Q] at dvd
  have un := (JetComparison.unit_iff u).2 (pt ▸ one)
  have val : Ctx.value a₀ (u.comp ι) ∘ coef n S 𝔷 κ τ.T' = Ctx.value a (u.comp ι) ∘ coef n S 𝔷 κ τ.T' := funext fun c => by
    have := JetComparison.kill (u.comp ι) ((JetComparison.unit_iff _).2 (pt' ▸ hg)) (sup_le on' (fun r (h : r ∈ RingHom.ker ι) => (congrArg u.f h).trans (map_zero _)) (same _ (M.mem dp (M.lev ▸ (τ.le.trans τ.le').1) r c)))
    rw [RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact (JetComparison.frac_eq un ((JetComparison.unit_iff _).2 (pt' ▸ G.one))).2 this.symm
  have key := M.ratio_eq dp τ r c₀ c' ι ge ge' dv u (pt ▸ G'.loc)
    (fun r h => JetComparison.kill u ((JetComparison.unit_iff _).2 (pt ▸ hf)) (sup_le on ((Ideal.span_singleton_le_iff_mem u.ker).2 t) (cut r h))) sm (xQ_eq_map_dat_Q _ (u.comp ι).f).symm su.simple un
    ((JetComparison.unit_iff _).2 (pt ▸ G'.one))
  rw [val, ← M.letter, ← M.letter] at key
  exact ratio_dvd τ sm (G'.sure pt on).1.simple su.simple dvd (key · su.live) live

end ArtinAllFields.EF.Rat.CompressionFaces
