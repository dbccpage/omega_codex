import Gln.GaussianModel.Ramanujan.Pairing.DerivedProduct

namespace ArthurParameters.Tower

open CategoryTheory Limits RamanujanBound Axes Pairing Function ZeroObject
open scoped ENNReal

noncomputable section

set_option linter.unusedSectionVars false

section

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {D' : Type*} [Category D'] [Preadditive D'] [HasZeroObject D'] [HasShift D' ℤ] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  {m : D → ℝ≥0∞} {A B C : D}

structure IsMass (m : D → ℝ≥0∞) : Prop where
  zero {A : D} : IsZero A → m A = 0
  ext {A B C : D} : IsExt A B C → m B ≤ m A + m C
  retract {A B : D} : Retract A B → m A ≤ m B
  shift (A : D) (n : ℤ) : m (A⟦n⟧) ≤ m A

namespace IsMass

variable (h : IsMass m)
include h

theorem congr (e : A ≅ B) : m A = m B := (h.retract e.retract).antisymm (h.retract e.symm.retract)

theorem comap (F : D' ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] : IsMass fun A => m (F.obj A) :=
  ⟨fun z => h.zero (F.map_isZero z), fun t => h.ext (t.map F), fun r => h.retract (r.map F), fun A n => (h.congr ((F.commShiftIso n).app A)).trans_le (h.shift ..)⟩

theorem eq_of_ext (t : IsExt A B C) (z : m C = 0) : m A = m B :=
  le_antisymm (by grw [h.ext t.inv, h.shift, z, zero_add]) (by grw [h.ext t, z, add_zero])

theorem exists_rank [IsTriangulated D] : ∃ ρ : RankFn D, (∀ A, ρ.rk (𝟙 A) = m A) ∧ ∀ {A B : D} (f : A ⟶ B) (n : ℤ), ρ.rk (f⟦n⟧') ≤ ρ.rk f := by
  refine ⟨⟨fun {X Y} f => ⨅ S : {S // ∃ (a : X ⟶ S) (b : S ⟶ Y), a ≫ b = f}, m S, ?_, ?_, ?_⟩, fun A => ?_, fun f n => ?_⟩
  · exact nonpos_iff_eq_zero.1 (iInf_le_of_le ⟨0, 0, 0, zero_comp⟩ (h.zero (isZero_zero D)).le)
  · rintro _ _ _ _ _ g ⟨u, v, rfl⟩
    exact le_iInf fun ⟨S, a, b, e⟩ => iInf_le_of_le ⟨S, u ≫ a, b ≫ v, by simp [← e]⟩ le_rfl
  · intro _ B _ _ _ f g t u v
    refine ENNReal.le_iInf_add_iInf fun ⟨S, a, b, e⟩ ⟨S', c, d, e'⟩ => ?_
    obtain ⟨U, q, tq⟩ := IsTri.cocone (biprod.desc g (-b))
    obtain ⟨_, ti⟩ := (IsTri.biprod B S).inv
    obtain ⟨_, f', tf, -, w⟩ := ti.octahedral_cocone tq (s := f) (by simpa)
    obtain ⟨u', hu⟩ := tq.lift (biprod.lift u a) (by simp [e])
    obtain ⟨_, tf⟩ := tf.rot
    obtain ⟨V, s, ts⟩ := IsTri.cone (biprod.lift (-c) f')
    obtain ⟨_, tp⟩ := (IsTri.biprod S' U).rot
    obtain ⟨_, _, tv, -⟩ := ts.exists_octahedron tp (by rw [biprod.lift_snd]; exact tf)
    obtain ⟨v', hv⟩ := ts.desc (biprod.desc d (q ≫ biprod.fst ≫ v)) (by simp [reassoc_of% w, e'])
    exact iInf_le_of_le ⟨V, u' ≫ biprod.inr ≫ s, v', by simp [hv, reassoc_of% hu]⟩
      ((h.ext (tv.isExt.of_rot.iso₃ (shiftNegShift S (1 : ℤ)))).trans_eq (add_comm ..))
  · exact le_antisymm (iInf_le_of_le ⟨A, 𝟙 _, 𝟙 _, by simp⟩ le_rfl) (le_iInf fun ⟨S, a, b, e⟩ => h.retract ⟨a, b, e⟩)
  · exact le_iInf fun ⟨S, a, b, e⟩ => iInf_le_of_le ⟨_, a⟦n⟧', b⟦n⟧', by simp [← e]⟩ (h.shift ..)

end IsMass

variable {R : Type} [Ring R] [BigLength R] {𝔅 : Type} [BooleanAlgebra 𝔅] {U V : Ops 𝔅 (ModuleCat.{0} R)} {c : 𝔅}

open Classical in
def finiteLengthRank (U : Ops 𝔅 (ModuleCat.{0} R)) (c : 𝔅) : ℝ≥0∞ := if elen U.obj < ⊤ then .ofReal (bigRank U c) else ⊤

theorem sum_colourLength_le {ι : Type} [Fintype ι] {c : ι → 𝔅} (d : Pairwise (Disjoint on c)) : ∑ i, finiteLengthRank U (c i) ≤ elen U.obj := by
  obtain h | h := eq_top_or_lt_top (elen U.obj)
  · simp [h]
  have (s : Finset ι) : ∑ i ∈ s, bigRank U (c i) ≤ bigRank U (s.sup c) := by
    induction s using Finset.cons_induction with
    | empty => simpa using bigRank_nonneg
    | cons i s n ih => grw [Finset.sum_cons, Finset.sup_cons, ih, bigRank_sup (Finset.disjoint_sup_right.2 fun j m => d (by grind))]
  simp only [finiteLengthRank, h, ite_true]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => bigRank_nonneg]
  exact ENNReal.ofReal_le_of_le_toReal ((this _).trans bigRank_le)

theorem colourLength_le : finiteLengthRank U c ≤ elen U.obj := by simpa using sum_colourLength_le (U := U) (c := fun _ : Unit => c) Subsingleton.pairwise

theorem colourLength_le_add_of_exact {S : ShortComplex (Ops 𝔅 (ModuleCat.{0} R))} (s : S.Exact) : finiteLengthRank S.X₂ c ≤ finiteLengthRank S.X₁ c + finiteLengthRank S.X₃ c := by
  by_cases a : elen S.X₁.obj < ⊤; swap; · simp [finiteLengthRank, a]
  by_cases b : elen S.X₃.obj < ⊤; swap; · simp [finiteLengthRank, b]
  have h : elen S.X₂.obj < ⊤ := (BigLength.finite R).prop_X₂_of_exact ((Ops.exact_iff _).1 s) a b
  simp only [finiteLengthRank, a, b, h, ite_true]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le
  rw [bigRank_exact s h]
  exact add_le_add ((le_add_of_nonneg_left bigRank_nonneg).trans (bigRank_exact (ShortComplex.exact_kernel S.f) a).ge)
    ((le_add_of_nonneg_right bigRank_nonneg).trans (bigRank_exact (ShortComplex.exact_cokernel S.g) b).ge)

variable (F : D ⥤ Ops 𝔅 (ModuleCat.{0} R))

def bigMass (c : 𝔅) (A : D) : ℝ≥0∞ := ∑' j : ℤ, finiteLengthRank (F.obj (A⟦j⟧)) c

theorem isMass_bigMass [F.IsHomological] (c) : IsMass (bigMass F c) := by
  have zero {U : Ops 𝔅 (ModuleCat.{0} R)} (z : IsZero U) : finiteLengthRank U c = 0 :=
    nonpos_iff_eq_zero.1 (colourLength_le.trans_eq (elength_zero ((IsZero.iff_id_eq_zero _).2 congr(($(z.eq_of_src (𝟙 _) 0)).f))))
  refine ⟨fun z => ENNReal.tsum_eq_zero.2 fun j => zero (F.map_isZero (Functor.map_isZero _ z)), fun t => ?_, fun r => ENNReal.tsum_le_tsum fun j => ?_, fun A n => ?_⟩
  · refine le_of_le_of_eq (ENNReal.tsum_le_tsum fun j => ?_) ENNReal.tsum_add
    obtain ⟨_, _, _, t⟩ := t.shift j
    exact colourLength_le_add_of_exact (F.map_distinguished_exact _ t)
  all_goals have mono {U V : Ops 𝔅 (ModuleCat.{0} R)} (f : U ⟶ V) [Mono f] : finiteLengthRank U c ≤ finiteLengthRank V c :=
    (colourLength_le_add_of_exact (S := .mk (X₁ := 0) 0 f zero_comp) ((ShortComplex.exact_iff_mono _ rfl).2 ‹_›)).trans_eq (by rw [zero (isZero_zero _), zero_add])
  · exact mono ((r.map (shiftFunctor D j)).map F).i
  · exact (ENNReal.tsum_le_tsum fun j => mono (F.mapIso (shiftAdd A n j)).inv).trans_eq ((Equiv.addLeft n).tsum_eq fun j => finiteLengthRank (F.obj (A⟦j⟧)) c)

theorem abs_le_bigMass (h : HasChi F A) : ENNReal.ofReal |bigChi F A c| ≤ bigMass F c A := by
  grw [bigChi, abs_altSum_le (h.support c) fun _ => bigRank_nonneg, finsum_eq_sum _ (h.support c), ENNReal.ofReal_sum_of_nonneg fun _ _ => bigRank_nonneg,
    ENNReal.sum_le_tsum]
  simp [bigMass, finiteLengthRank, h.lt_top]

end

open CochainComplex hiding shiftFunctor

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {k : Type} [Field k] {X : Variety k} [Algebra X.A B] [IsNoetherianRing X.A]
  {s : 𝔸.Setting X} {J : Ideal X.A} {𝔅 : Type} [BooleanAlgebra 𝔅] (e : s.ColourSections J 𝔅) {V : X.Mod} {E : 𝔸.Large R} {P : GradedComplex 𝒜 R}

theorem isMass_esize : IsMass (esize : 𝔸.Large R → _) := ⟨esize_eq_zero.2, esize_le_add, fun {A _} i => by
  rw [Large.esize_eq_esum_first, Large.esize_eq_esum_first]
  exact finiteSupportSum_mono fun j => Finset.sum_le_sum fun n _ => (congrArg (Large.hrank · _ j) i.retract).ge.trans (RankFn.le_mid ..), fun _ _ => (esize_shift ..).le⟩

variable (V) in
abbrev massOf (c : 𝔅) (P : GradedComplex 𝒜 R) : ℝ≥0∞ := bigMass (e.coh R) c (((s.times R V).mapHomotopyCategory _).obj ((HomotopyCategory.quotient _ _).obj P))

variable (V) in
def mass (c : 𝔅) (E : 𝔸.Large R) : ℝ≥0∞ := massOf e V c (s.res E)

variable (v : s.Admits J V)
include v

theorem mass_eq (c) (p : s.Presents P E) : mass e V c E = massOf e V c P := by
  obtain ⟨K, f, g, a, i, w⟩ := (s.enough s.flat s.N).exists_roof (p.iso.some ≪≫ (s.presents E).iso.some.symm).hom
  have key {L} (f : K ⟶ L) (b : ∀ n, 𝔸.acyclic R s.Z s.N (L.X n)) (i : IsIso ((𝔸.Q R).map f)) : massOf e V c K = massOf e V c L := by
    refine ((isMass_bigMass (e.coh R) c).comap ((s.times R V).mapHomotopyCategory _)).eq_of_ext
      (isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished f)).isExt (ENNReal.tsum_eq_zero.2 fun j => nonpos_iff_eq_zero.1 (colourLength_le.trans_eq ?_))
    exact (e.objectLength_coh (K := (s.timesComplex R V).obj (mappingCone f)) (fun _ => s.kills_times v.kills _) j).trans (Large.isZero_iff.1
      (((𝔸.isTri_cone _).isIso_left.1 (v.isIso a b f i)).of_iso ((𝔸.Q R).mapIso (mappingCone.mapHomologicalComplexIso f (s.times R V)))) _ _)
  exact (key f (s.presents E).acyclic (w ▸ inferInstance)).symm.trans (key g p.acyclic i)

theorem isMass_mass (c) : IsMass (mass (R := R) e V c) := by
  have h := (isMass_bigMass (e.coh R) c).comap ((s.times R V).mapHomotopyCategory (.up ℤ))
  refine ⟨fun {E} z => ?_, fun x => ?_, fun {E F} i => ?_, fun E n => ?_⟩
  · obtain ⟨C, le⟩ := v.exists_esize_le
    have : IsZero (s.tensor V E) := esize_eq_zero.1 (by simpa [esize_eq_zero.2 z] using le R E)
    exact ENNReal.tsum_eq_zero.2 fun j => nonpos_iff_eq_zero.1 (colourLength_le.trans_eq
      ((e.objectLength_coh (K := (s.timesComplex R V).obj (s.res E)) (fun _ => s.kills_times v.kills _) j).trans (Large.isZero_iff.1 this _ _)))
  · obtain ⟨K, L, f, hK, hL, ⟨i, j, l⟩⟩ := (s.enough s.flat s.N).exists_cone x
    rw [mass_eq e v c ⟨hK, ⟨i⟩⟩, mass_eq e v c ⟨hL, ⟨j⟩⟩, mass_eq e v c ⟨summable_acyclic.cone f hK hL, ⟨l⟩⟩]
    exact h.ext (isTri_of_mem (HomotopyCategory.mappingCone_triangleh_distinguished f)).isExt
  · obtain ⟨H, f, t⟩ := IsTri.cocone i.i
    obtain rfl : f = 0 := zero_of_comp_mono i.i t.zero
    obtain ⟨⟨a, ⟨u⟩⟩, b, ⟨w⟩⟩ := And.intro (s.presents H) (s.presents E)
    obtain ⟨l, -⟩ := (𝔸.isTri_cone (0 : s.res H ⟶ s.res E)).cone_unique (t.of_iso (g' := w.hom ≫ i.i) u.symm w.symm (.refl _))
    rw [mass_eq e v c ⟨summable_acyclic.cone 0 a b, ⟨l⟩⟩]
    exact h.retract (.map ⟨mappingCone.inr 0, mappingCone.desc 0 0 (𝟙 _) (by simp), by simp⟩ _)
  · obtain ⟨b, ⟨w⟩⟩ := s.presents E
    rw [mass_eq e v c (P := (s.res E)⟦n⟧) ⟨fun _ => b _, ⟨((𝔸.Q R).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso w⟩⟩]
    exact (h.congr (((HomotopyCategory.quotient _ _).commShiftIso n).app _)).trans_le (h.shift ..)

theorem abs_le_mass (h : isFin _ E) (c) : ENNReal.ofReal |s.cls e V E c| ≤ mass e V c E := abs_le_bigMass _ (e.hasChi (v.finOn e (s.presents E) (v.fin h)))

theorem exists_sum_mass_le : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (E : 𝔸.Large R) {ι : Type} [Fintype ι] {c : ι → 𝔅}, Pairwise (Disjoint on c) →
    ∑ i, mass e V (c i) E ≤ C * esize E := by
  obtain ⟨⟨C, h⟩, C', h'⟩ := And.intro (𝔸.exists_tsum_cohomologyLength_le 0) v.exists_esize_le
  refine ⟨C * C', fun R _ _ E ι _ c d => ?_⟩
  grw [Nat.cast_mul, mul_assoc, ← h', ← h]
  exact (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).ge.trans (ENNReal.tsum_le_tsum fun j => (sum_colourLength_le d).trans_eq
    (e.objectLength_coh (K := (s.timesComplex R V).obj (s.res E)) (fun _ => s.kills_times v.kills _) j))

end

end ArthurParameters.Tower
