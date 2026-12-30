import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.CriticalPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.UnitEquation.BlochKatoAnnihilator
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.GeneralCharacters
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))} {fr : Frame (halfSystemType B t) K} {e : P.EmbeddingIndex ≃ Fin fr.n}
  {χ : Z.Twist K} {k : GQ → ℤ}
namespace BlochKatoMultivector

variable (P χ) in
def loc (v : P.V) (s : PadicAbsoluteGaloisGroup₂ p) : (Qp p)ˣ := χ (Lines.inK _ (B.dec (P.g v) s))

theorem loc_eq {v} (g : P.G v) : loc P χ v g = χ (P.loc v g) := congrArg χ (Lines.inK_of_mem _)

theorem isChar (v) : ArtinSoluble.P.IsChar (P.F v).fixingSubgroup (loc P χ v) := ⟨fun a x b y => by rw [loc_eq ⟨a, x⟩, loc_eq ⟨b, y⟩, ← map_mul, ← map_mul, ← loc_eq]; rfl,
  continuousOn_iff_continuous_restrict.2 (Units.continuous_val.comp ((χ.continuous.comp (P.loc v).continuous).congr fun g => (loc_eq g).symm))⟩

theorem wt_eq (hK : Ground B K) (h : Crit B T t χ k) {v b j} {s : PadicAbsoluteGaloisGroup₂ p} (q : (P.s v b j).toAlgHom.comp (P.F v).val = s.toAlgHom.comp (P.F v).val) :
    ArtinSoluble.P.wt (loc P χ v) s = k (P.emb b ⟨v, j⟩) ∧ (1 ≤ k (P.emb b ⟨v, j⟩) ↔ b = t) := by
  obtain ⟨𝒢, _, _, _, ⟨A⟩⟩ := Rec.exists_ab _ B.odd (CriticalPoints.exists_root P hK v)
  obtain ⟨ψ, l, e, w, r⟩ := h.exists_local hK v A
  exact ⟨by rw [(A.hasWts_iff fun g => (loc_eq g).trans (e g).symm).1 w, ← (r b j).1, Rec.emb, Rec.emb, q], (r b j).2⟩

variable (P W t k) in
theorem general (hK : Ground B K) (hT : IsLevel K T) (v) :
    ∀ᶠ χ in Wt0.general K T W, Crit B T t χ k → ¬ ArtinSoluble.P.HasBePeriod (P.F v).fixingSubgroup (ArtinSoluble.P.ofChar (loc P χ v)) := by
  by_contra n
  obtain ⟨ψ, hψ⟩ := (not_eventually.1 n).exists
  rw [Classical.not_imp, not_not] at hψ
  have := System.zpFinite hT
  obtain ⟨a, far⟩ := P.exists_far hK v
  obtain ⟨f, hf⟩ := PointsOnArcs.descend hψ.1.toIsPt
  refine n ((Wt0.general_ne hT (g := P.loc v a) (fun o => far.inf _ _ _ _ hψ.1 (hf _ ▸ f.toMonoidHom.isOfFinOrder o)) (ψ (P.loc v a))).mono fun χ ne h b => ne ?_)
  rw [← loc_eq, ← loc_eq]
  refine eqOn_of_bePeriod B.odd (P.F v).fixingSubgroup_isOpen (isChar v) (isChar v) (funext fun s => ?_) b hψ.2 a.2
  obtain ⟨_, q⟩ := (P.list v).bij.2 (s.toAlgHom.comp (P.F v).val)
  rw [(wt_eq hK h q).1, (wt_eq hK hψ.1 q).1]

theorem bk (hf : P.IsFrame t fr e) (hK : Ground B K) (hd : P.IsDets d) (h : Crit B T t χ k)
    (nb : ∀ v, ¬ ArtinSoluble.P.HasBePeriod (P.F v).fixingSubgroup (ArtinSoluble.P.ofChar (loc P χ v))) {c} (hc : P.IsCharacterMultivector z t χ k (fun v => Mix.ev T W χ ∘ d v) c) :
    fr.BK ∅ χ (P.glue c ∘ e.symm) := by
  classical
  have eD : ∀ i, decAt B.toZ (fr.base (e i)) = B.dec (P.g i.1) := fun i => funext fun s => by rw [hf.base, B.dec_apply, B.dec₀_eq]; rfl
  have eH : ∀ i, fr.H (e i) = (P.F i.1).fixingSubgroup := fun i => by
    rw [Mix.Loc.H_eq]; ext s; rw [P.fld, ← eD]; rfl
  have eL : ∀ i, fr.loc χ (e i) = loc P χ i.1 := fun i => by unfold Frame.loc; rw [eD]; rfl
  have cov : ∀ i, ∀ s ∈ fr.typ (e i), ∃ j, (P.s i.1 t j).toAlgHom.comp (P.F i.1).val = s.toAlgHom.comp (P.F i.1).val := fun i s m => by
    obtain ⟨⟨b, j⟩, q⟩ := (P.list i.1).bij.2 (s.toAlgHom.comp (P.F i.1).val)
    have := mem_half.1 m
    rw [hf.base, ← B.dec₀_eq, ← TypesAndFrames.side_eq P hK, ← q, (P.list _).side] at this
    exact ⟨j, this ▸ q⟩
  have no : ∀ w, w ∉ above p ∅ := fun _ ⟨_, m, _⟩ => m
  constructor <;> refine e.surjective.forall.2 fun i => ?_
  · refine fun s => ⟨(absurd · (no _)), fun _ m => ?_⟩
    obtain ⟨j, q⟩ := cov i s m
    obtain ⟨w, l⟩ := wt_eq hK h q
    obtain ⟨n, r⟩ := Int.le.dest (l.2 rfl)
    exact ⟨n, by rw [eL, w, ← r]; simp [add_comm]⟩
  · rw [eH, eL]; intro q
    obtain ⟨w, l⟩ := wt_eq hK h (b := !t) (j := i.2) rfl
    rw [ArtinSoluble.P.wt_congr (P.F _).fixingSubgroup_isOpen q, ArtinSoluble.P.wt_eps] at w
    exact t.not_ne_self (l.1 (le_of_eq (by exact_mod_cast w)))
  · rw [eH, eL]; exact ⟨(absurd · (no _)), fun _ x => nb _ x.1⟩
  · rw [Function.comp_apply, e.symm_apply_apply, Frame.place, hf.base, ← B.place_eq]; intro g m
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support m)
    exact ⟨B.mem_D.2 ⟨_, rfl⟩, (P.loc _ s).2⟩
  rw [Function.comp_apply, e.symm_apply_apply, Frame.sub, if_neg (no _), eH, eL, eD]; intro y m
  obtain ⟨x, ex, dag⟩ := hc i.1
  choose μ x' Ω eμ _ ex q using fun j => (ex j).2
  obtain rfl : μ = fun _ => loc P χ i.1 := funext₂ fun j g => Units.ext (eμ j g)
  have mem : ∀ s s' : PadicAbsoluteGaloisGroup₂ p, s⁻¹ * s' ∈ (P.F i.1).fixingSubgroup ↔ s'.toAlgHom.comp (P.F i.1).val = s.toAlgHom.comp (P.F i.1).val := fun s s' => by
    simp [AlgHom.ext_iff, AlgEquiv.symm_apply_eq]
  rw [Places.glue, Gal.val, Finsupp.linearCombination_mapDomain]
  have inj : ∀ a b, (P.s i.1 t a)⁻¹ * P.s i.1 t b ∈ (P.F i.1).fixingSubgroup → a = b := fun a b m =>
    congrArg Prod.snd (@(P.list i.1).bij.1 (t, a) (t, b) ((mem _ _).1 m).symm)
  have := Mix.UnitEquationBranches.kills B.odd (P.F i.1).fixingSubgroup_isOpen (isChar i.1) (nb i.1) inj (Φ := fr.typ (e i)) (by simpa only [mem] using cov i)
    ex (hd i.1) (Mix.ev T W χ).toRingHom (c := c i.1)
  simp only [fun j (g : P.G i.1) => q j g g.2, map_div₀] at dag
  simp only [loc_eq] at this
  specialize this dag i.2 m
  exact this

end ArtinSoluble.L.CharacterCase.BlochKatoMultivector
