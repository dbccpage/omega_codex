import Gln.ArtinConjecture.AllFields.EveryField.Compressions.TwoFlags.TriangularLifts
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.TwoFlags.SignInvolution
noncomputable section
namespace ArtinAllFields.EF.Rat.Two
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O B B' Λ J : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [CommRing B'] [CommRing Λ] [Algebra Λ B]
  {D : Setting p} {n b m : ℕ} {S : D.K.Lev} {v : WildPrime D.K}
open ArtinAllFieldsProofs.SmoothAdjoinEquations (lo hi)
open RingHom (ker)

abbrev withParameter (P : Pl D Empty n B) (ζ : B) : Pl D Unit n B := ⟨P.toSol, fun _ => ζ, P.r⟩
section
variable (O D n)
abbrev zeta : PlainUniversalRing O D Unit n := (uP O D Unit n).l ()
@[irreducible] def inc : PlainUniversalRingEmpty O D n →ₐ[O] PlainUniversalRing O D Unit n := ((uP O D Unit n).toChain 0).hom O
@[irreducible] def zetaTurnAlgHom : PlainUniversalRingEmpty O D n →ₐ[O] PlainUniversalRing O D Unit n := ((uP O D Unit n).turn (zeta O D n)).hom O
@[irreducible] def put (c : PlainUniversalRingEmpty O D n) : PlainUniversalRing O D Unit n →ₐ[O] PlainUniversalRingEmpty O D n := (withParameter (uP O D Empty n) c).hom O
end

theorem comp_inc (f : PlainUniversalRing O D Unit n →ₐ[O] B) : (uP O D Empty n).map (f.comp (inc O D n)) = bare ((uP O D Unit n).map f) := by
  rw [TripodSolutions.FigureSolutions.map_comp, inc, Pl.map_hom (Pl.toChain_mem isAssociativeExponents_zero Pl.uP_mem'), Pl.toChain_map, toChain_eq]; rfl
theorem map_comp_trn_eq_turn (f : PlainUniversalRing O D Unit n →ₐ[O] B) : (uP O D Empty n).map (f.comp (zetaTurnAlgHom O D n)) = ((uP O D Unit n).map f).turn (f (zeta O D n)) := by
  rw [TripodSolutions.FigureSolutions.map_comp, zetaTurnAlgHom, Pl.map_hom, RealPair.turn_map]; rfl
  intro a
  have z (i) : residue (PlainUniversalRing O D Unit n) (Ser.X O i) = 0 := (residue_eq_zero_iff _).2 (Ser.X_mem i)
  have {B : Type} [CommRing B] : (Pl.of fun _ => 0 : Pl D Unit n B).turn 0 = .of fun _ => 0 :=
    RealPair.turn_zero (P := .of fun _ => 0) (Loc.ext rfl rfl rfl (funext₂ fun _ _ => El.ext (by simp [Pl.turn]) rfl)) fun _ => rfl
  rw [← residue_eq_zero_iff, ← Pl.co_map, RealPair.turn_map, show residue _ (zeta O D n) = 0 from z _, uP, Pl.map_of]
  simp only [z, this, Pl.co_of]
theorem map_comp_put_eq_withL {c} (m : c ∈ maximalIdeal _) (f : PlainUniversalRingEmpty O D n →ₐ[O] B) : (uP O D Unit n).map (f.comp (put O D n c)) = withParameter ((uP O D Empty n).map f) (f c) := by
  rw [TripodSolutions.FigureSolutions.map_comp, put, Pl.map_hom]; rfl
  rintro (a | _ | a); exacts [Pl.uP_mem' (J := Empty) (.inl a), m, Pl.uP_mem' (J := Empty) (.inr (.inr a))]

variable (O n b S) in
@[irreducible] def two : Ideal (PlainUniversalRing O D Unit (n + n + 1)) := letI P := uP O D Unit (n + n + 1)
  (conditionSolutionIdeal O 0 D.K.G (RankInduction₂.blk D b) S).map (inc O D _) ⊔ (⨆ a, .span {P.co a - (withParameter ((uP O D Empty _).map (inc O D _)) (P.l ())).co a}) ⊔ ⨆ v ∈ DistinguishedWildPrimes D,
    (⨆ (g) (a) (c), .span {(P.c v g).y (hi a) (hi c) - ((P.c v g).y (lo a) (lo c) + (P.l () * ∏ j, P.t j) * corner v (P.c v g).y a c)}) ⊔
    ((⨆ (g) (a) (c) (_ : Out (up v.1) a c), .span {corner v (P.c v g).y a c}) ⊔ ⨆ (g : Dec v.1) (a) (_ : g.1 ∈ Tors v.1), .span {corner v (P.c v g).y a a})

def AllTied (P : Pl D Unit (n + n + 1) B) : Prop := ∀ v ∈ DistinguishedWildPrimes D, Tied (P.l () * ∏ j, P.t j) fun g => (P.c v g).y

theorem two_le (f : PlainUniversalRing O D Unit (n + n + 1) →ₐ[O] B) : two O n b S ≤ ker f ↔ conditionSolutionIdeal O 0 D.K.G (RankInduction₂.blk D b) S ≤ ker (f.comp (inc O D _)) ∧
    (uP O D Unit _).map f = withParameter ((uP O D Empty _).map (f.comp (inc O D _))) (f (zeta O D _)) ∧ AllTied ((uP O D Unit _).map f) := by
  rw [two, sup_le_iff, sup_le_iff, and_assoc, zeta]
  generalize uP O D Unit (n + n + 1) = P
  refine and_congr Ideal.map_le_iff_le_comap (and_congr ?_ ?_)
  · simp only [iSup_le_iff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, sub_eq_zero, ← Pl.co_map]; exact Pl.co_inj.symm
  · simp only [iSup_le_iff, sup_le_iff, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub, sub_eq_zero, map_add, map_mul, map_prod, ← corner_map f, AllTied, tied_iff]; rfl

theorem exists_ker (I : Ideal B) : ∃ (C : Type) (_ : CommRing C) (_ : Algebra O C) (f : B →ₐ[O] C), ker f = I ∧ Surjective f :=
  ⟨_, _, _, Ideal.Quotient.mkₐ O I, Ideal.mk_ker, Ideal.Quotient.mk_surjective⟩

theorem noeth_two (ne : two O n b S ≠ ⊤) : IsNoetherianRing (_ ⧸ two O n b S) := by
  obtain ⟨B, _, _, f, k, -⟩ := exists_ker (O := O) (two O n b S)
  obtain ⟨l, e, -⟩ := (two_le f).1 k.ge
  obtain ⟨C, _, _, π, su, kπ⟩ : ∃ (C : Type) (_ : CommRing C) (_ : IsCNL C) (π : PlainUniversalRingEmpty O D (n + n + 1) →+* C), Surjective π ∧ ker π = plainSolutionIdeal O 0 D.K.G S :=
    ⟨_, _, RealPair.std_zero_K_G.isCNL_quotient_plainSolutionIdeal₂, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  refine noeth_of π su (inc O D _) ne (fun _ m => k.le (l (Ideal.mem_sup_left (kπ.le m)))) (zeta O D _) fun i => ?_
  have : f (Ser.X O i) = ((uP O D Unit _).map f).co i := by rw [Pl.co_map, uP, Pl.co_of]
  simp only [← k, RingHom.mem_ker, map_sub, sub_eq_zero, this, e]
  obtain a | _ | a := i
  exacts [.inr ⟨_, Pl.co_map (f.comp (inc O D _)) (uP O D Empty _) (.inl a)⟩, .inl rfl, .inr ⟨_, Pl.co_map (f.comp (inc O D _)) (uP O D Empty _) (.inr (.inr a))⟩]

theorem hasJetLifting_two (le : b + 2 * D.b ≤ n) {E : LocalAtP.Scal O} {z : PlainUniversalRing O D Unit (n + n + 1) →ₐ[O] E.Λ} (loc : IsLocalHom z) (zero : z (zeta O D _) = 0)
    (sm : SmoothAt (plainLocalToUniversal O D Empty _) (plainLocalIdeal O D 0 D.K.G) (plainSolutionIdeal O 0 D.K.G S) (ker (z.comp (inc O D _))))
    (av : (uP O D Empty _).Avoids O 1 (ker (z.comp (inc O D _)))) : HasJetLifting (two O n b S) z := by
  rintro R R' f onto x rfl l
  obtain ⟨l, e, ti⟩ := (two_le x.f).1 l
  obtain ⟨ζ, eζ⟩ := onto (x.f (zeta O D _))
  have nil : R.r ζ = 0 := by rw [← Lat.r_map f, eζ, x.res, zero, map_zero]
  have loc' := RealPair.loc_comp loc (inc O D _)
  rw [← Tay.comp_pt] at sm av loc'; rw [← Tay.comp_f] at l e
  generalize x.comp (inc O D _) = y at sm av loc' l e
  rw [← eζ] at e; rw [e] at ti
  choose t et using fun j => onto (y.sol.t j)
  obtain ⟨F, eF⟩ := LocalAtP.Lo.K.toFlag ((RealPair.std_zero_K_G.jet_iff y).1 (le_sup_left.trans l)).toIsPlainLocalData ((cond_le y.f).1 (le_sup_right.trans l))
  have dg (v g i) : y.pt ((uP O D Empty _).δ v g i) = y.pt (((uP O D Empty _).c v g).y i i) :=
    FaithfulSMul.algebraMap_injective _ E.κ (by rw [← y.res, ← y.res]; exact congrArg (fun P => R'.r (P.δ v g i)) eF.symm)
  choose Y a tY fY using lift_tied (s := ζ * ∏ j, t j) le onto (by rw [map_mul, nil, zero_mul]) F.loc (by simp only [map_mul, map_prod, et]; exact ti)
    (y₀ := LocalAtP.Lo.ys ((uP O D Empty _).map y.pt).toLoc) (fun _ _ _ _ => y.res _) (fun v g i k => Pl.uP_mem y.pt (.inl (.loc (.c v g (.y i k)))))
    fun v i k ne => (av v ne).imp fun g h => by rw [RingHom.mem_ker, map_sub, map_mul, dg, dg, epow, AlgHom.commutes] at h; exact h
  have F' : LocalAtP.Lo.Flag (RankInduction₂.blk D b) O E.Λ t Y := ⟨fun _ => False.elim, fun _ => False.elim, a⟩
  obtain ⟨w, s, rfl, eL⟩ := (RealPair.space_sols loc' RealPair.std_zero_K_G sm).lift (x := y) ⟨rfl, le_sup_left.trans l⟩ onto (LocalAtP.Lo.K.ofFlag F')
    (by rw [LocalAtP.Lo.flag_map _ (map_zero f)]; simp only [fY, comp_def, et]; exact eF)
  obtain ⟨u, lu, eu⟩ := RealPair.exists_isLocalHom_sol_eq_of_isNilpotent (x := w) loc' (Form.nil_of_r nil)
  have ui : u.comp (inc O D _) = w := RealPair.sol_ext (RealPair.loc_comp lu _) ((comp_inc u.f).trans ((congrArg bare eu).trans (bare_eq s.le)))
  refine ⟨u, (two_le _).2 ?_, RealPair.sol_ext lu ((congrArg (Pl.map f) eu).trans e.symm)⟩
  rw [← Tay.comp_f, ui, show u.f (zeta O D _) = ζ from congrArg (·.l ()) eu]
  refine ⟨sup_le s.le ((cond_le w.f).2 (show Cond.ideal O _ w.sol.toLoc = ⊥ by rw [eL, F'.ideal])), eu, show AllTied u.sol from ?_⟩
  rw [eu]; simp only [AllTied, eL]; exact tY

end ArtinAllFields.EF.Rat.Two
