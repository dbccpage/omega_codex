import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Dimension.FlatnessAndHeight
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.AutomorphicLocus.Dimension.TateFormula
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ClearPoints.WildCharacters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Unobstructedness
noncomputable section
namespace ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
open ArtinSoluble ArtinSoluble.CA Gal IsLocalRing Function RankInduction₂ RankInduction₂.InnerPoints
open Ideal.Quotient (mkₐ)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {O B R : Type} [CommRing O] [IsScal p O] [CommRing B] [Algebra O B] [CommRing R]

variable (S) in
def IsSupportedOnLevel (c : TCo D.K n) : Prop := ∀ v i, c = .a v i → v.1 ∈ S.primes

variable (S) in
structure Wide (g : 𝕋 O D.K n →ₐ[O] B) : Prop where
  loc : IsLocalHom g
  rel : rel₀ O n S ≤ RingHom.ker g
  w : g (Ser.X O (.par .w)) = 0
  ex : ∃ d : Fin (D.K.d * (n + 1) + 1 + Fintype.card (TamePrime₂ S) * (n + 1)) → _, (∀ a, d a ∈ Tan g (RingHom.ker g)) ∧
    ∀ b : _ → B, (∀ c, IsSupportedOnLevel S c → ∑ a, b a * d a (Ser.X O c) = 0) → ∀ a, b a = 0

variable (D) in
theorem exists_eps : ∃ g, D.K.ε g ≠ 1 := by
  obtain ⟨u, hu⟩ := isUnit_one_sub_self_of_mem_nonunits ((p : ℤ_[p]) ^ D.a) (Ideal.pow_mem_of_mem (maximalIdeal _) PadicInt.p_nonunit _ D.a_pos)
  obtain ⟨g, m, rfl⟩ := D.eps_onto u
  exact ⟨⟨g, D.mem_K g m (by simp [hu])⟩, fun (e : eps p g = 1) => by simpa [e, NeZero.ne p] using hu.symm⟩

variable [IsCNL B] [IsDomain B] [CharZero B] {𝔶 : Ideal (𝒰 O D.K n)}

theorem at_sheet (U : IsUnobstructed₃ 𝔶 S) : Cond.At {} 𝔶 := U.at_of_std (b := n + 1) ⟨fun _ _ _ => (if_neg (by omega)).symm, nofun⟩

theorem wide (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) (U : IsUnobstructed₃ 𝔶 S) (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (e : Cond.locus {} 𝔶 S = RingHom.ker f)
    (tr : ∀ d ∈ Tan f (sols O n S), (∀ v i, d ((uS O _ n).η v i) = 0) → (∀ v : TamePrime D.K, v.1 ∈ S.primes → d ((uS O _ n).mat (frob v.1)).trace = 0) →
      ∀ g : D.K.ε.ker, d ((uS O _ n).mat g.1).trace = 0) : Wide S (f.comp (data O _ n)) := by
  have ok := at_sheet U
  have N := e ▸ U.nice ok
  have := N.prime
  have l : sols O n S ≤ RingHom.ker f := le_sup_left.trans N.ge
  have eq {a} (e : Cond.Eqn O {} (uS O D.K n).toLoc a) : f a = 0 := N.ge (Ideal.mem_sup_right e.mem)
  have s := (sols_le_ker f).1 l
  obtain ⟨u, hu, sp⟩ := InnerPoints.exists_span y.prime y.spans
  have hu : f u ≠ 0 := fun z => hu (N.le z)
  have ht j : f ((uS O D.K n).t j) ≠ 0 := fun z => (U.t_mem ok j).1 (e.ge z)
  obtain ⟨d, m, ind⟩ := exists_independent_tangentVectors f N.ge (fun v => RankInduction₂.deep_of_mem ((hS.mem _ (S.mem_primes.1 v.1.2)).resolve_left v.2)) (exists_eps D) ht hu sp (fun v i j ne => by
    obtain ⟨ν, unr, one⟩ := FlaggedLoci.exists_unram v.1
    refine ⟨⟨_, frob_mem v.1⟩, fun z => ne ?_⟩
    simpa using Purity₃.ClearPoints.mem_iff U ok rfl (i := i) ν one (fun _ => unr) (I := {i}) (J := {j}) (e.ge (by simpa [epow] using z))) N.avoids
  have m a : d a ∈ Tan f (RingHom.ker f) := ⟨(m a).1, fun r (z : f r = 0) => by
    obtain ⟨u, u0 : f u ≠ 0, h⟩ := Smo.sat_iff.1 ((U.sat_eq ok ⟨N.prime, e.le, N.le, N.avoids⟩).ge (e.ge z))
    simpa [(m a).1, z, u0] using (m a).2 _ h⟩
  have := Rep.local_comp f (data O _ n)
  refine ⟨this, (rel₀_le_ker _).2 ⟨fun v i => by simp only [AlgHom.comp_apply, data_δ]; exact s.chr v i,
    fun v m i => (congrArg f (data_X (.η v i))).trans (congrFun (s.η_zero v m) i)⟩, (congrArg f (data_X _)).trans (eq .w),
    fun a => d a ∘ₗ (data O _ n).toLinearMap, fun a => ⟨(SerAux.tan_comp (m a) _).1, fun r z => (m a).2 _ z⟩, fun b z => ?_⟩
  have m : ∑ a, b a • d a ∈ Tan f (RingHom.ker f) := Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (m a)
  have z c (h : IsSupportedOnLevel S c) : (∑ a, b a • d a) ((uS O D.K n).dat.co c) = 0 := by simpa [data_X] using z c h
  specialize ind b
  generalize ∑ a, b a • d a = d at m z ind
  have hd : d ∈ Tan f (sols O n S) := ⟨m.1, fun r h => m.2 r (l h)⟩
  have η v i : d ((uS O _ n).η v i) = 0 := z (.η v i) nofun
  have co {M : Mat n (𝒰 O D.K n)} (h : d ((M - 1).charpoly.coeff n) = 0) : d M.trace = 0 := by
    have := congrArg d (M - 1).trace_eq_neg_charpoly_coeff
    rwa [Matrix.trace_sub, Matrix.trace_one, map_sub, ← nsmul_one, map_nsmul, FlaggedLoci.tan_one m, smul_zero, sub_zero, Fintype.card_fin, Nat.add_sub_cancel, map_neg, h, neg_zero] at this
  refine ind (fun g => co (charpoly_const l ht hu sp hd (tr d hd η fun v h => co (z (.a v (.last n)) (by rintro _ _ ⟨⟩; exact h))) (fun v _ g => ?_) g n)) η
  obtain ⟨J, hJ⟩ := (frame_unit (O := O) (F := D.K) (n := n) v).map f.toRingHom.mapMatrix
  have := rep_frame (φ := f.toRingHom) l v g
  rw [← hJ, SemiconjBy, ← Units.mul_inv_eq_iff_eq_mul] at this
  have : f (∑ i, ((uS O D.K n).c v g).y i i) = f ((uS O _ n).mat g.1).trace := by
    simpa [Matrix.trace, rep_apply, toMat_apply] using (Matrix.trace_units_conj ..).symm.trans (congrArg Matrix.trace this)
  have sub {a b} (h : f (a - b) = 0) : d a = d b := sub_eq_zero.1 ((map_sub ..).symm.trans (m.2 _ h))
  rw [← sub ((RingHom.sub_mem_ker_iff f).2 this), map_sum]
  exact Finset.sum_eq_zero fun i _ => (sub (eq (.chr v g i))).trans (by simpa [Dat.co, Par.co, Sol.dat, FlaggedLoci.tan_one m] using z (.par (.δ v g i)) nofun)

theorem far_wide (y : IsBase A 𝔶) : ∀ᶠ S in far A, ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (_ : IsDomain B) (_ : CharZero B) (g : _ →ₐ[O] B),
    RankInduction₂.hecke (Cond.locus {} 𝔶 S) = RingHom.ker g ∧ Wide S g := by
  filter_upwards [y.eventually_isUnobstructed, far_isLevel, far_trace y] with S U hS tr
  have ok := at_sheet U
  have N := U.nice ok
  have := N.prime
  have := U.isCompleteNoetherianLocal_locus ok
  have := FlaggedLoci.local_mk (O := O) (Cond.locus {} 𝔶 S)
  have : CharZero (_ ⧸ Cond.locus {} 𝔶 S) := VerticalConstants.charZero (O := O) (p := p) fun z => (U.p_mem ok).1 (Ideal.Quotient.eq_zero_iff_mem.1 ((map_natCast _ p).trans z))
  exact ⟨_ ⧸ Cond.locus {} 𝔶 S, _, _, ‹_›, inferInstance, ‹_›, (mkₐ O _).comp (data O _ n), Ideal.ext fun _ => Ideal.Quotient.eq_zero_iff_mem (I := Cond.locus {} 𝔶 S) |>.symm,
    wide y hS.1 U _ Ideal.mk_ker.symm (tr _ N.prime (le_sup_left.trans N.ge) N.le)⟩

omit [CharZero B] in
theorem tan_chr {g : 𝕋 O D.K n →ₐ[O] B} [IsLocalHom g] (l : rel₀ O n S ≤ RingHom.ker g) {d} (hd : d ∈ Tan g (rel₀ O n S)) {v : WildPrime D.K} (b : LocBasis v.1) {i}
    (z : ∀ k, d (Ser.X O (.par (.δ v (b.g k) i))) = 0) (x) : d (Ser.X O (.par (.δ v x i))) = 0 := by
  have := FlaggedLoci.isCNL_dualNumber (B := B)
  obtain ⟨φ, _, h₁, h₂⟩ := FlaggedLoci.exists_dual hd
  have c := ((rel₀_le_ker (S := S) φ).1 fun r m => TrivSqZeroExt.ext ((h₁ r).trans (l m)) ((h₂ r).trans (hd.2 r m))).1 v i
  obtain ⟨χ, c, e⟩ : ∃ χ : Dec v.1 →* DualNumber B, RankInduction₂.IsChar χ ∧ ∀ x, d (Ser.X O (.par (.δ v x i))) = (χ x).snd :=
    ⟨⟨⟨_, c.tors 1 ((b.tors 1).2 (by simp))⟩, c.mul⟩, c, by simp [uT, Dat.of, Par.of, h₂]⟩
  simp only [e] at z ⊢
  let H := (χ.eqLocus (((TrivSqZeroExt.inlAlgHom B B B).comp (TrivSqZeroExt.fstHom B B B)).toMonoidHom.comp χ)).copy {x | (χ x).snd = 0}
    (Set.ext fun x => ⟨TrivSqZeroExt.ext (x := χ x) (y := .inl (χ x).fst) rfl, congrArg TrivSqZeroExt.snd⟩)
  have : CompactSpace (Dec v.1) := isCompact_iff_compactSpace.1 (show IsClosed (Dec v.1 : Set D.K.G) from v.1.place.isClosed_D.preimage continuous_subtype_val).isCompact
  exact Gal.Det.mem_of_dual b.l b.g b.dual (H := H) (cont_snd c.cont).isClosed_zero z (fun x o => congrArg TrivSqZeroExt.snd (c.tors x ((b.tors x).2 o))) x

def coord {κ : WildPrime D.K → Type} (b : ∀ v, κ v → Dec v.1) : Fin (n + 1) × (Sigma κ ⊕ TamePrime₂ S ⊕ TamePrime₂ S) → TCo D.K n
  | (i, .inl ⟨v, k⟩) => .par (.δ v (b v k) i)
  | (i, .inr (.inl v)) => .η ⟨v.1.1, v.2⟩ i
  | (i, .inr (.inr v)) => .a ⟨v.1.1, v.2⟩ i

variable (n S) in
theorem exists_coords (m : WildPrime D.K → ℕ) (b : ∀ v, Fin (m v) → Dec v.1) (e : ∀ v, m v = v.1.place.locDeg D.K.G + 1) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → TCo D.K n),
    Fintype.card ι = (n + 1) * (2 * D.K.d + S.primes.card + Fintype.card (TamePrime₂ S)) ∧ (∀ v i k, .par (.δ v (b v k) i) ∈ Set.range x) ∧
      ∀ (v : TamePrime D.K) i, v.1 ∈ S.primes → .η v i ∈ Set.range x ∧ .a v i ∈ Set.range x := by
  have := Fintype.ofFinite (WildPrime D.K)
  refine ⟨Fin (n + 1) × ((Σ v : WildPrime D.K, Fin (m v)) ⊕ TamePrime₂ S ⊕ TamePrime₂ S), inferInstance, coord b, ?_,
    fun v i k => ⟨(i, .inl ⟨v, k⟩), rfl⟩, fun v i m => ⟨⟨(i, .inr (.inl ⟨⟨v, m⟩, v.2⟩)), rfl⟩, (i, .inr (.inr ⟨⟨v, m⟩, v.2⟩)), rfl⟩⟩
  have : Fintype.card (WildPrime D.K ⊕ TamePrime₂ S) = Fintype.card S.primes :=
    Fintype.card_congr (.trans (.sumCongr (Equiv.subtypeSubtypeEquivSubtype (p := (· ∈ S.primes)) (q := Wild) fun h => Wild.mem h S).symm (.refl _)) (.sumCompl fun v : S.primes => Wild v.1))
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, e, Finset.sum_add_distrib, sum_deg, ← Fintype.card_eq_sum_ones, Fintype.card_coe] at this ⊢
  rw [← this]; ring

omit [CharZero B] in
theorem coords {g : 𝕋 O D.K n →ₐ[O] B} [IsLocalHom g] {I : Ideal (𝕋 O D.K n)} (rel : rel₀ O n S ≤ I) (l : I ≤ RingHom.ker g) (w : Ser.X O (.par .w) ∈ I)
    (off : ∀ c, ¬ IsSupportedOnLevel S c → Ser.X O c ∈ I) : ∃ (ι : Type) (_ : Fintype ι) (x : ι → 𝕋 O D.K n),
      Fintype.card ι = (n + 1) * (2 * D.K.d + S.primes.card + Fintype.card (TamePrime₂ S)) ∧ ∀ d ∈ Tan g I, (∀ i, d (x i) = 0) → d = 0 := by
  have b (v : WildPrime D.K) := (nonempty_locBasis D.f1 v.2).some
  obtain ⟨ι, _, x, card, wild, tame⟩ := exists_coords n S _ (fun v => (b v).g) fun _ => rfl
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom g
  refine ⟨ι, _, fun a => Ser.X O (x a), card, fun d hd z => ?_⟩
  suffices ∀ c, d (Ser.X O c) = 0 from Ser.tan_ext g hd (Tan g ∅).zero_mem this
  have z : ∀ c ∈ Set.range x, d (Ser.X O c) = 0 := Set.forall_mem_range.2 z
  rintro ((_ | ⟨v, y, i⟩) | ⟨v, i⟩ | ⟨v, i⟩)
  · exact hd.2 _ w
  · exact tan_chr (rel.trans l) ⟨hd.1, fun r m => hd.2 r (rel m)⟩ (b v) (fun k => z _ (wild v i k)) y
  all_goals by_cases m : v.1 ∈ S.primes
  · exact z _ (tame v i m).1
  · refine hd.2 _ (rel ?_)
    simp only [rel₀, Ser.cut, Submodule.mem_iInf]
    exact fun _ _ _ _ _ _ h => congrFun (h.2 v m) i
  · exact z _ (tame v i m).2
  · exact hd.2 _ (off _ fun o => m (o v i rfl))

theorem Wide.height {g : 𝕋 O D.K n →ₐ[O] B} (h : Wide S g) [IsNoetherianRing R] (π : 𝕋 O D.K n →+* R) (su : Surjective π) (φ : R →+* B) (ρ : 𝕋 O D.K n →ₐ[O] 𝕋 O D.K n)
    (eq : ∀ a, φ (π a) = g (ρ a)) (rel : rel₀ O n S ≤ RingHom.ker π) (w : π (Ser.X O (.par .w)) = 0) (off : ∀ c, ¬ IsSupportedOnLevel S c → π (Ser.X O c) = 0)
    (own : ∀ c, IsSupportedOnLevel S c → ρ (Ser.X O c) - Ser.X O c ∈ rel₀ O n S) : (RingHom.ker φ).height ≤ (D.K.d * (n + 1) - 1 + (n + 1) * S.primes.card : ℕ) := by
  obtain ⟨_, l, -, d, m, ind⟩ := h
  have := Rep.local_comp g ρ
  have eq a : φ (π a) = g.comp ρ a := eq a
  obtain ⟨ι, _, x, card, co⟩ := coords (g := g.comp ρ) rel (fun r m => by rw [RingHom.mem_ker, ← eq, RingHom.mem_ker.1 m, φ.map_zero]) w off
  have ind : LinearIndependent B fun a => d a ∘ₗ ρ.toLinearMap := Fintype.linearIndependent_iff.2 fun b z => ind b fun c o => by
    have e a : d a (ρ (Ser.X O c)) = d a (Ser.X O c) := by rw [← sub_eq_zero, ← map_sub]; exact (m a).2 _ (l (own c o))
    simpa [e] using LinearMap.congr_fun z (Ser.X O c)
  have m a : d a ∘ₗ ρ.toLinearMap ∈ Tan (g.comp ρ) (RingHom.ker (g.comp ρ)) := ⟨(SerAux.tan_comp (m a) ρ).1, fun r z => (m a).2 (ρ r) z⟩
  obtain ⟨c, ht, le⟩ := height_add_le (p := p) π su φ (g.comp ρ) eq x co _ m ind
  have : c + 1 ≤ D.K.d * (n + 1) + (n + 1) * S.primes.card := by linarith only [le, card]
  exact ht.trans (Nat.cast_le.2 (by clear * - this; omega))

theorem Wide.retract {g : 𝕋 O D.K n →ₐ[O] B} (h : Wide S g) [IsNoetherianRing R] (ι : R →+* 𝕋 O D.K n) (r : 𝕋 O D.K n →+* R) (rel : rel₀ O n S ≤ RingHom.ker r)
    (inv : ∀ a, r (ι a) = a) (sc : ∀ a : O, ι (r (algebraMap _ _ a)) = algebraMap _ _ a) (own : ∀ c, IsSupportedOnLevel S c → ι (r (Ser.X O c)) - Ser.X O c ∈ rel₀ O n S)
    (off : ∀ c, ¬ IsSupportedOnLevel S c → ι (r (Ser.X O c)) ∈ rel₀ O n S) {w} (hw : ι w = Ser.X O (.par .w)) :
    (((RingHom.ker g).comap ι).map (Ideal.Quotient.mk (.span {w}))).height ≤ (D.K.d * (n + 1) - 1 + (n + 1) * S.primes.card : ℕ) := by
  have l : .span {w} ≤ RingHom.ker (g.toRingHom.comp ι) := (Ideal.span_singleton_le_iff_mem _).2 ((congrArg g hw).trans h.w)
  have := h.height ((Ideal.Quotient.mk (.span {w})).comp r) (Ideal.Quotient.mk_surjective.comp (LeftInverse.surjective inv)) (Ideal.Quotient.lift _ (g.toRingHom.comp ι) l)
    ⟨ι.comp r, sc⟩ (fun _ => rfl) (fun a m => by simp [show r a = 0 from rel m]) (by simp [← hw, inv]) (fun c o => by simp [(inv _).symm.trans (rel (off c o))]) own
  exact (congrArg Ideal.height (Ideal.ker_quotient_lift _ l)).ge.trans this

end ArtinAllFields.EF.Sh.AutomorphicLocus.LocusDimension
