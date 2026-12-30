import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Density.Cramer
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.UnitEquation.BlochKatoMultivector
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.ZetaFormComparison.PluckerDependence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SpreadingOut.Chart
noncomputable section
namespace ArtinSoluble.L.CharacterCase.CharacterDensity
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W]
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))} {χ : Z.Twist K} {k : GQ → ℤ} {v : P.V} {𝒢 R : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [CommRing R]

variable (P v) in
abbrev Chains : Type := Fin (P.a v) → commutator (P.G v) →₀ Qp p

def toCond (f : Qp p →+* R) (c : ∀ v, Chains P v) : P.Cond R := fun v i => ((c v i).mapRange f f.map_zero).mapDomain Subtype.val

theorem val_cond (f : Qp p →+* R) (c : ∀ v, Chains P v) (i y) : Gal.val (toCond f c v i) y = ∑ g ∈ (c v i).support, f (c v i g) * y g :=
  (Finsupp.linearCombination_mapDomain ..).trans (Finsupp.sum_mapRange_index (by simp))

variable (z t χ k) in
def Kills (c : Chains P v) : Prop := ∃ e : Fin (P.a v) → PadicAbsoluteGaloisGroup₂ p → ℂ_[p],
  (∀ i, Rec.IsExp (P.F v) z (fun s => BlochKatoMultivector.loc P χ v s) (P.s v t i) (k (P.emb t ⟨v, i⟩)) (e i)) ∧ ∀ i l, (c i).sum (fun g x => x • e l g.1.1) = 0

theorem toGal_eq (A : Rec.Ab (P.F v) 𝒢) {ψ : Rec.Char p 𝒢} (e : ∀ g, ψ (A.gal g) = χ (P.loc v g)) : A.toGal ψ = fun s => (BlochKatoMultivector.loc P χ v s).1 := by
  funext s; unfold Rec.Ab.toGal; split_ifs with m
  · rw [e, ← BlochKatoMultivector.loc_eq]
  · simp [BlochKatoMultivector.loc, Lines.inK, (P.fld v s).not.1 m]

theorem exists_dual (hK : Ground B K) (h : Crit B T t χ k) (nb : ¬ ArtinSoluble.P.HasBePeriod (P.F v).fixingSubgroup (ArtinSoluble.P.ofChar (BlochKatoMultivector.loc P χ v)))
    {e : Fin (P.a v) → _} {l : Fin (P.a v) → ℤ} (ex : ∀ i, Rec.IsExp (P.F v) z (fun s => BlochKatoMultivector.loc P χ v s) (P.s v t i) (l i) (e i)) (i : Option (Fin (P.a v))) :
    ∃ c, ∀ j, Gal.val c (Option.elim' (fun g => ArtinSoluble.P.toPadicComplex₂ (χ (P.loc v g)).1 - 1) (fun j g => e j g.1) j) = (1 : Matrix _ _ ℂ_[p]) i j := by
  choose μ x Ω eμ _ ex q using fun j => (ex j).2
  obtain rfl : μ = fun _ => BlochKatoMultivector.loc P χ v := funext₂ fun j g => Units.ext (eμ j g)
  have Ω0 : ∀ j, Ω j ≠ 0 := fun j => by obtain ⟨_, _, _, _, -, -, -, -, n, -⟩ := ex j; exact n
  have ind : LinearIndependent (Qp p) (Option.elim' (fun g : P.G v => (BlochKatoMultivector.loc P χ v g).1 - 1) fun j g => x j g) := Fintype.linearIndependent_iff.2 fun a s => by
    have s : ∀ g : P.G v, a none * ((BlochKatoMultivector.loc P χ v g).1 - 1) + ∑ j, a (some j) * x j g = 0 := fun g => by simpa using congrFun s g
    have a0 : ∀ j, a (some j) = 0 := congrFun (exp_independent z B.odd (P.F v).fixingSubgroup_isOpen (BlochKatoMultivector.isChar v) (s := P.s v t)
      (fun a b m => congrArg Prod.snd (@(P.list v).bij.1 (t, a) (t, b) (.symm (by simpa [AlgHom.ext_iff, AlgEquiv.symm_apply_eq] using m)))) (fun e => nb e.1) ex
      (a := fun j => a (some j)) ⟨-a none, fun g m => by simp [Mix.Loc.ofChar_eq]; linear_combination s ⟨g, m⟩⟩)
    obtain ⟨g, far⟩ := P.exists_far hK v
    refine Option.forall.2 ⟨by_contra fun n => far.inf _ _ _ _ h ?_, a0⟩
    rw [show χ (P.loc v g) = 1 by simpa [a0, n, sub_eq_zero, BlochKatoMultivector.loc_eq] using s g]; exact .one
  refine (Mix.UnitEquationBranches.exists_dual ArtinSoluble.P.toPadicComplex₂ ind (w := Option.elim' 1 Ω) (Option.forall.2 ⟨one_ne_zero, Ω0⟩) i).imp fun l h j => ?_
  rw [← h]; congr 1; ext g; cases j
  · simp [BlochKatoMultivector.loc_eq]
  · exact q _ g g.2

theorem base (hK : Ground B K) (hT : IsLevel K T) (hd : P.IsDets d) (h : Crit B T t χ k)
    (nb : ∀ v, ¬ ArtinSoluble.P.HasBePeriod (P.F v).fixingSubgroup (ArtinSoluble.P.ofChar (BlochKatoMultivector.loc P χ v))) {c : ∀ v, Chains P v} (hc : ∀ v, Kills z t χ k (c v)) :
    ∃ b r, P.IsCharacterMultivector z t χ k (fun v => Mix.ev T W χ ∘ d v) b ∧ ∀ F, P.IsForm F →
      Gal.app (Mix.ev T W χ ∘ F) (P.glue (toCond Mix.emb c)) = r * Gal.app (Mix.ev T W χ ∘ F) (P.glue b) := by
  choose x ex kill using hc
  suffices ∀ v, ¬ Set.EqOn (ZetaFormComparison.mu P χ v) PadicHodge.epsL (P.F v).fixingSubgroup ∧ ∃ b β,
      Gal.IsDagger (fun s => (Mix.up χ (P.loc v s) : 𝕌 p)) (Mix.ev T W χ ∘ d v) (fun i s => algebraMap ℂ_[p] _ (x v i s.1)) b ∧
      ∀ y : Fin (P.a v) → PadicAbsoluteGaloisGroup₂ p → Qp p, (∀ j, y j ∈ ArtinSoluble.P.Z1 (P.F v).fixingSubgroup (ArtinSoluble.P.ofChar (ZetaFormComparison.mu P χ v))) →
        1 * (Matrix.of fun i j => Gal.val (toCond Mix.emb c v i) fun g => Mix.emb (y j g)).det = β * (Matrix.of fun i j => Gal.val (b i) fun g => Mix.emb (y j g)).det by
    choose ne b β dag H using this
    obtain ⟨fr, e, hf⟩ := P.exists_frame t hK
    exact ⟨b, ∏ v, β v, fun v => ⟨x v, ex v, dag v⟩, fun F hF => by rw [← ZetaFormComparison.app_eq hf hT h.1 ne hF _ b _ β H, Finset.prod_const_one, one_mul]⟩
  intro v
  obtain ⟨𝒢, _, _, _, ⟨A⟩⟩ := Rec.exists_ab _ B.odd (CriticalPoints.exists_root P hK v)
  obtain ⟨ψ, -, e, -⟩ := h.exists_local hK v A
  obtain ⟨d₀, h₀⟩ := exists_isDet₀ A (CriticalPoints.finrank P v)
  obtain ⟨u, eu⟩ := DetMap.ev_dets hT hd A h₀
  have reg := CriticalPoints.reg hK h A e
  refine ⟨fun q => reg.2 (ContinuousMonoidHom.ext (A.gal_surj.forall.2 fun g => by rw [e, A.eps_gal, ← q g.2, ZetaFormComparison.mu_eq])), ?_⟩
  have co : ∀ i, Rec.IsCocycle (P.F v) (A.toGal ψ) (x v i) := fun i => Rec.IsExp.isCocycle (toGal_eq A e ▸ ex v i)
  obtain ⟨b, -, -, dag⟩ := exists_dagger₀ h₀ (CriticalPoints.finrank P v) reg co
  obtain ⟨b, dag⟩ := DetMap.dagger_map dag (algebraMap ℂ_[p] (𝕌 p)) (u.isUnit.map (Mix.ev T W χ)).ne_zero
    ⟨0, by have := A.two_le_finrank; rw [CriticalPoints.finrank] at this; omega⟩
  obtain ⟨β, H⟩ := exists_ratio (fun g => (at₀ ψ (d₀ g) : ℂ_[p])) (exists_dual hK h (nb v) (ex v)) (c := toCond ArtinSoluble.P.toPadicComplex₂ c v)
    (fun i => (val_cond ..).trans (Finset.sum_eq_zero fun g _ => by
      simp [show χ (P.loc v g) = 1 from Abelianization.commutator_subset_ker (χ.comp (P.loc v)).toMonoidHom g.2]))
    fun i j => (val_cond ..).trans (.trans (Finset.sum_congr rfl fun g _ => (Algebra.smul_def (c v i g) (x v j g.1.1)).symm) (kill v i j))
  refine ⟨b, algebraMap _ _ β * Mix.ev T W χ u, ?_, fun y hy => ?_⟩
  · convert dag using 1 <;> funext g
    exacts [congrArg (Mix.emb ·.1) (e g).symm, eu χ ψ h.1 e g]
  have cy : ∀ j, Rec.IsCocycle (P.F v) (A.toGal ψ) fun g => ArtinSoluble.P.toPadicComplex₂ (y j g) := fun j => by
    rw [toGal_eq A e]
    exact ⟨fun a m b n => by rw [(hy j).1 a m b n, Mix.Loc.ofChar_eq, map_add, map_mul]; rfl, AtZero.iso.continuous.comp_continuousOn ((hy j).2 .id)⟩
  obtain ⟨w, hw, -⟩ := existsUnique_wedge h₀ (CriticalPoints.finrank P v) reg co cy
  simp only [← e] at H
  rw [one_mul, mul_assoc]
  refine .trans ?_ (congrArg (_ * ·) (((isDagger_iff h₀ (CriticalPoints.finrank P v) _ _ reg co).1 dag).2 _ w cy hw).symm)
  rw [mul_comm, ← map_mul, ← H _ w hw, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, val_cond, map_sum, map_mul]; rfl

theorem exists_torus [IsFiniteZpModule p 𝒢] (hT : Wide (halfSystemType B t) K T) (A : Rec.Ab (P.F v) 𝒢) : ∃ (n : ℕ) (q : Cl K.toSubgroup T →ₜ* Multiplicative (Fin n → ℤ_[p])),
    (∀ g, q (toCl _ T (P.loc v g)) = 1 → IsOfFinOrder (A.gal g)) ∧ ∀ w ≠ v, ∀ g, q (toCl _ T (P.loc w g)) = 1 := by
  obtain ⟨n, q, -, -, ker⟩ := IsFiniteZpModule.exists_torus (p := p) 𝒢
  suffices ∀ i, ∃ l : Cl K.toSubgroup T →ₜ* Multiplicative ℤ_[p],
      (∀ g, l (toCl _ T (P.loc v g)) = 1 → (q (A.gal g)).toAdd i = 0) ∧ ∀ w ≠ v, ∀ g, l (toCl _ T (P.loc w g)) = 1 by
    choose l a b using this
    exact ⟨n, ⟨.mk' (fun g => .ofAdd fun i => (l i g).toAdd) fun x y => funext fun i => map_mul (l i) x y, continuous_pi fun i => (l i).continuous⟩,
      fun g e => (ker _).2 (funext fun i => a i g (congrFun e i)), fun w n g => funext fun i => b i w n g⟩
  intro i
  have mem : ∀ w g, ↑(P.loc w g) ∈ (B.place (P.g w)).D := fun w g => B.mem_D.2 ⟨g, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : ↥((B.place (P.g v)).D ⊓ K.toSubgroup) →ₜ* P.G v, ∀ g, e ⟨_, mem v g, (P.loc v g).2⟩ = g := by
    let f := ((B.dec (P.g v)).toMonoidHom.comp (P.F v).fixingSubgroup.subtype).codRestrict ((B.place (P.g v)).D ⊓ K.toSubgroup) fun s => ⟨mem v s, (P.loc v s).2⟩
    let e := MulEquiv.ofBijective f ⟨fun _ _ q => Subtype.ext (B.dec_injective _ (congrArg Subtype.val q)),
      fun g => (B.mem_D.1 g.2.1).elim fun s e => ⟨⟨s, (P.fld v s).2 (e ▸ g.2.2)⟩, Subtype.ext e⟩⟩
    have : CompactSpace (P.G v) := isCompact_iff_compactSpace.1 (P.F v).fixingSubgroup_isClosed.isCompact
    have c : Continuous e.toEquiv := ((B.dec _).continuous.comp continuous_subtype_val).subtype_mk _
    exact ⟨⟨e.symm.toMonoidHom, c.continuous_symm_of_equiv_compact_to_t2⟩, e.symm_apply_apply⟩
  obtain ⟨Q, sub, onto⟩ := hT.onto
  let j : Multiplicative ℤ_[p] →ₜ* Multiplicative ℚ_[p] := ⟨(PadicInt.Coe.ringHom (p := p)).toAddMonoidHom.toMultiplicative, continuous_subtype_val⟩
  obtain ⟨F, F1, F2, F3⟩ := onto (fun _ : Unit => B.place (P.g v)) (fun _ => P.reps.mem v) (fun _ _ _ _ _ => rfl) fun _ =>
    j.comp ((IsFiniteZpModule.coord i).comp (q.comp (A.gal.comp e)))
  obtain ⟨r, r0, l, hl⟩ := (show C.Lev.IsHom T fun x => (F x).toAdd from
    ⟨by simp, F.continuous, fun w n => F3 w fun k => n (k.elim (hT.level.pPlaces_subset ·) (sub ·))⟩).scale
  refine ⟨l, fun g o => ?_, fun w n g => ?_⟩
  · have := hl (P.loc v g)
    rw [o, F1 () _ (mem v g)] at this
    rw [← he g]; exact Subtype.ext (this.trans (zero_mul r))
  · exact Subtype.ext ((mul_eq_zero_iff_right r0).1 ((hl _).symm.trans (F2 _ (P.reps.mem w) (fun _ ⟨x, m, e⟩ => n (P.reps.inj v w x m e).symm) _ (mem w g))))

end ArtinSoluble.L.CharacterCase.CharacterDensity
