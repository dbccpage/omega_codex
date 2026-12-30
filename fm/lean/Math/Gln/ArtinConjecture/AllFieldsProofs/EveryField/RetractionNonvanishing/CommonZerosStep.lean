import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Annihilation
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.UniversalTwist
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.EulerFactorNonvanishing
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {m : Emb p u.K → ℤ} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
open scoped ArtinAllFields.EF.An
variable {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}

open ArtinAllFieldsProofs.RetractionZeroLocus.Univ (rep_eq isCycles)

omit [Fact (7 ≤ p)] [NeZero N] in
theorem map_toCl_lev {T T' : F.Lev} (l : T ≤ T') (g : F.G) : Cl.map le_rfl l (T'.toCl g) = T.toCl g := by
  rw [← cl_coe, ← cl_coe]; exact Cl.map_cl _ _ g.2

def pull {T T' : F.Lev} (l : T ≤ T') (r : Retr 𝒯 X T) : Retr 𝒯 X T' where
  φ := r.φ.comp (Cl.map le_rfl l)
  here g := by
    show r.φ (Cl.map le_rfl l (T'.toCl _)) = _
    rw [map_toCl_lev]; exact r.here g
  away := ⟨fun w hw g hg => by
      show r.φ (Cl.map le_rfl l (T'.toCl g)) = 1
      rw [map_toCl_lev]; exact r.away.triv w hw g hg,
    fun _ hw => ((Set.mem_empty_iff_false _).1 hw).elim⟩

theorem pull_apply {T T' : F.Lev} (l : T ≤ T') (r : Retr 𝒯 X T) (g : F.G) : (pull l r).φ (T'.toCl g) = r.φ (T.toCl g) :=
  congrArg r.φ (map_toCl_lev l g)

theorem pull_rep {T T' : F.Lev} (l : T ≤ T') (r : Retr 𝒯 X T) : (pull l r).rep x = r.rep x := by
  have e : (pull l r).φ.comp T'.toCl = r.φ.comp T.toCl := ContinuousMonoidHom.ext fun g => pull_apply l r g
  simp only [Retr.rep, e]

def retractionPullback {T T' : F.Lev} (l : T ≤ T') (r : TameUnramifiedRetraction 𝒯 X S T) : TameUnramifiedRetraction 𝒯 X S T' :=
  ⟨pull l r.1, ⟨fun _ hw => ((Set.mem_empty_iff_false _).1 hw).elim, fun w hw g hg => by
      rw [pull_apply]; exact r.2.1.unr w hw g hg⟩, fun g => by rw [pull_apply]; exact r.2.2 g⟩

variable (t j) in
theorem xi_pull {T T' : F.Lev} (l : T ≤ T') (r : Retr 𝒯 X T) (hrep : (r.rep x).IsRep (𝕀 R 𝒯.G) T.set) (ne : (tames T).Nonempty)
    (hhere : cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R))))
    (haway : ∀ {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : ∀ v : B.PrimesAboveP F.K, IsPos t ((PowerSeries.C (R := R)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (hc : IsCond (atU f) (locTw 𝒯.π (cpt x u)) c) :
    ∃ w : (𝕀 R 𝒯.G)ˣ, (pull l r).xi t j x f c = f (inc R _ w) * (f (inc R _ (eul (r.rep x) T T')) * r.xi t j x f c) := by
  have : IsCNL (𝕀 R 𝒯.G) := {}
  obtain ⟨w, H⟩ := xi_level (B := B) hrep ne l
  have cyc₀ := isCycles t j (c := c) r r (fun _ => rfl) hhere haway hpos hc
  have cyc : IsCycles (f.comp (inc R _)) (r.rep x) (Univ.conds t j x f c) := by
    rw [rep_eq x r r (fun _ => rfl)]; exact cyc₀
  refine ⟨w, ?_⟩
  have e1 : (pull l r).xi t j x f c = MC.xi (f.comp (inc R _)) (r.rep x) T' (Univ.conds t j x f c) := by
    show MC.xi _ ((pull l r).rep x) T' _ = _
    rw [pull_rep]; rfl
  have e2 : r.xi t j x f c = MC.xi (f.comp (inc R _)) (r.rep x) T (Univ.conds t j x f c) := rfl
  rw [e1, e2, H A _ _ cyc, RingHom.comp_apply, map_mul, map_mul, mul_assoc]


variable (t j) in
theorem step_core {T T' : F.Lev}
    (hisRep : ∀ (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R))))
    (haway : ∀ (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : Small S x → ∀ v : B.PrimesAboveP F.K, AtEdge (𝕆.of R) (atInf x v) ∧
      IsPos t ((PowerSeries.C (R := R)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (h : Good X S x) (k : IsHalf x f c) (dp : S.DeepLE T) (tk : tameKer X.set S.set T ≠ ⊤)
    (st : T.DeepLE T' ∧ ∀ v ∈ T'.primes \ T.primes, ¬ IsOfFinOrder (T.toCl (Gal.frob v)) ∧
      (T.toCl (Gal.frob v) ∈ tameKer X.set S.set T → tameKer X.set S.set T = ⊤))
    (P : Ideal A) (hP : P.IsPrime)
    (hyp : ∀ r : TameUnramifiedRetraction 𝒯 X S T, f (inc R _ (eul (r.1.rep x) T T')) * r.1.xi t j x f c ∈ P)
    (r : TameUnramifiedRetraction 𝒯 X S T) : r.1.xi t j x f c ∈ P := by
  refine MonoC.step_core t j hisRep hhere haway hpos h k dp (T'.primes \ T.primes)
    (fun v hv hmem => tk ((st.2 v hv).2 hmem)) (fun r'' => ⟨1, ?_⟩) r
  rw [Units.val_one, one_mul]
  exact hyp r''

variable (t j) in
theorem step {T T' : F.Lev}
    (hisRep : ∀ (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hhere : ∀ (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ (PowerSeries.C (R := R))))
    (haway : ∀ (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hpos : Small S x → ∀ v : B.PrimesAboveP F.K, AtEdge (𝕆.of R) (atInf x v) ∧
      IsPos t ((PowerSeries.C (R := R)).comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (h : Good X S x) (k : IsHalf x f c) (dp : S.DeepLE T) (tk : tameKer X.set S.set T ≠ ⊤)
    (st : T.DeepLE T' ∧ ∀ v ∈ T'.primes \ T.primes, ¬ IsOfFinOrder (T.toCl (Gal.frob v)) ∧
      (T.toCl (Gal.frob v) ∈ tameKer X.set S.set T → tameKer X.set S.set T = ⊤)) :
    Ideal.span (Set.range fun r : TameUnramifiedRetraction 𝒯 X S T => r.1.xi t j x f c) ≤
      (Ideal.span (Set.range fun r : TameUnramifiedRetraction 𝒯 X S T' => r.1.xi t j x f c)).radical := by
  rw [Ideal.span_le]
  rintro _ ⟨r, rfl⟩
  show r.1.xi t j x f c ∈ (Ideal.span (Set.range fun r : TameUnramifiedRetraction 𝒯 X S T' => r.1.xi t j x f c)).radical
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro P ⟨hP, hPp⟩
  have hT : Small T x := h.toSmall.mono dp.le
  refine step_core t j hisRep hhere haway hpos h k dp tk st P hPp (fun r'' => ?_) r
  obtain ⟨w, hw⟩ := xi_pull t j st.1.le r''.1 (hisRep r''.1 hT) hT.tame (hhere r''.1) (haway r''.1)
    (fun v => (hpos h.toSmall v).2) k.cond
  have mem : (retractionPullback st.1.le r'').1.xi t j x f c ∈ P := hP (Ideal.subset_span ⟨retractionPullback st.1.le r'', rfl⟩)
  rw [show (retractionPullback st.1.le r'').1 = pull st.1.le r''.1 from rfl, hw] at mem
  exact (hPp.mem_or_mem mem).resolve_left fun m => hPp.ne_top (Ideal.eq_top_of_isUnit_mem _ m ((w.isUnit.map _).map f))

end ArtinAllFieldsProofs.RetractionZeroLocus
