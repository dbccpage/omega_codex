import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.FlaggedSolutions
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Loci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.JetLifting
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
open RingHom (ker)
variable {p m n c k : ℕ} [Fact p.Prime] {O R B σ ι : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {𝔠 : Cond D.K}
  [CommRing R] [Algebra O R] [CommRing B] [Algebra O B] {𝔞 𝔭 : Ideal (PlainUniversalRing O D Empty n)} {𝔶 : Ideal (𝒰 O D.K n)}

theorem map_plainToLadder : (uP O D Empty n).map (plainToLadder O D n) = plain (uS O D.K n) Empty.elim := Pl.map_hom (Pl.plain_mem RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal nofun)
theorem map_toK_eq_plain : (uP O D Empty n).map (toK O D Empty n) = plain (uP O D Empty n).toSol Empty.elim :=
  (Pl.map_hom (P := (uP O D Empty n).toK) (Pl.plain_mem (fun a => Pl.uP_mem' (.inl a)) nofun)).trans (congrArg (plain (J := Empty) (uP O D Empty n).toSol) (funext nofun))

theorem map_plain (f : B →ₐ[O] R) (P : Sol D.K n B) : (plain P Empty.elim).map f = plain (P.map f) Empty.elim :=
  (Pl.plain_map f.toRingHom ..).trans (congrArg _ (Subsingleton.elim ..))
theorem map_comp {C : Type} [CommRing C] [Algebra O C] (f : B →ₐ[O] R) (g : C →ₐ[O] B) (P : Pl D Empty n C) : P.map (f.comp g) = (P.map g).map f := rfl

theorem plain_sub (h : c + k ≤ n) (P : Sol D.K n R) : plain (P.sub c k) Empty.elim = (plain P Empty.elim).sub c k := by
  have el (y : Mat n R) : ⟨Summands₂.sm c k y, 0⟩ = submatrixElement c k P.t ⟨y, 0⟩ := El.ext rfl (by ext; simp [submatrixElement, blockParameter₂])
  refine Pl.ext rfl rfl rfl (funext₂ fun _ _ => el _) (funext fun _ => el _) rfl (funext fun _ => el _) rfl (funext fun g => ?_)
  simp only [plain, Pl.push, Pl.sub, comp_apply, id]; split_ifs
  exacts [rfl, (Summands₂.submatrix_block_one h).symm]

scoped instance local_comp (f : B →ₐ[O] R) (g : Ser O σ →ₐ[O] B) [IsLocalHom f] [IsLocalHom g] : IsLocalHom (f.comp g) := ⟨fun a u => .of_map g a (.of_map f _ u)⟩

include p in
theorem local_alg (f : Ser O σ →ₐ[O] R) [IsLocalHom f] : IsLocalHom (algebraMap O R) := ⟨fun a u => (AnalyticLocalRing.loc (B := Ser O σ)).1 a (.of_map f _ (by rwa [f.commutes]))⟩

theorem hom_ext [IsLocalRing R] [AnalyticLocalRing O R] (f g : PlainUniversalRing O D Empty n →ₐ[O] R) [IsLocalHom f] (e : (uP O D Empty n).map f = (uP O D Empty n).map g) : f = g :=
  Ser.hom_ext f g (by simpa only [Pl.co_inj, Pl.co_map, uP, Pl.co_of] using e)

section
variable {f : PlainUniversalRing O D Empty n →ₐ[O] R} {P : Sol D.K n R} (e : (uP O D Empty n).map f = plain P Empty.elim)
include e
theorem f_t (j) : f ((uP O D Empty n).t j) = P.t j := congrArg (·.t j) e
theorem f_δ (v g i) : f ((uP O D Empty n).δ v g i) = P.δ v g i := congrArg (·.δ v g i) e
theorem f_x (g i k) : f (((uP O D Empty n).x g).y i k) = (P.x g).y i k := congrArg (fun P => (P.x g).y i k) e

theorem f_avoids {I : Ideal R} : (uP O D Empty n).Avoids O 1 (I.comap f) ↔ P.Avoids O 1 I := by
  simp only [Par.Avoids, Ideal.mem_comap, map_sub, map_mul, f_δ e, FlaggedLoci.map_epow]

theorem f_ideal : (𝔠.ideal O (uP O D Empty n).toLoc).map f ⊔ Cond.ideal O {} P.toLoc = 𝔠.ideal O P.toLoc := by
  rw [Cond.map_ideal, show (uP O D Empty n).toLoc.map f = (plain P Empty.elim).toLoc from congrArg (·.toLoc) e]
  refine (sup_le (Ideal.span_le.2 fun r h => ?_) (Ideal.span_mono fun r h => ?_)).antisymm (Ideal.span_le.2 fun r h => ?_)
  · cases h
    case tors => exact Ideal.zero_mem _
    all_goals refine Cond.Eqn.mem ?_
    exacts [.w, .tri _ _ _ _ ‹_›, .chr .., .wt _ _ _ _ ‹_› ‹_›, .zero _ ‹_›, .cut _ _ _ _ ‹_›, .half _ _ _ _ ‹_› ‹_›, .tie _ _ _ _ ‹_›, .modp _ ‹_› ‹_›]
  · cases h with
    | w => exact .w
    | tri _ _ _ _ h => exact .tri _ _ _ _ h
    | chr => exact .chr ..
    | tors _ _ _ h => exact .tors _ _ _ h
    | _ => simp_all [Across]
  · have k {r} (h : 𝔠.Eqn O (plain P Empty.elim).toLoc r) := Ideal.mem_sup_left (T := Cond.ideal O {} P.toLoc) h.mem
    cases h with
    | w => exact (k .w :)
    | tri v g i j h => exact (k (.tri v g i j h) :)
    | chr v g i => exact (k (.chr v g i) :)
    | tors v g j h => exact Ideal.mem_sup_right (Cond.Eqn.mem (.tors v g j h))
    | wt v g i j h h' => exact (k (.wt v g i j h h') :)
    | zero j h => exact (k (.zero j h) :)
    | cut v g i j h => exact (k (.cut v g i j h) :)
    | half v g i j h h' => exact (k (.half v g i j h h') :)
    | tie v g i j h => exact (k (.tie v g i j h) :)
    | modp a h h' => exact (k (.modp a h h') :)

theorem pall_le_comap_sup_ideal {I : Ideal R} (h : plainSolutionIdeal O 0 D.K.G S ≤ I.comap f) : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ (I ⊔ 𝔠.ideal O P.toLoc).comap f :=
  sup_le (h.trans (Ideal.comap_mono le_sup_left)) (Ideal.map_le_iff_le_comap.1 (le_sup_of_le_right (le_sup_left.trans (f_ideal e).le)))

theorem f_sub [IsLocalRing R] [AnalyticLocalRing O R] [l : IsLocalHom f] (h : c + k ≤ n) {g : PlainUniversalRing O D Empty k →ₐ[O] B} {Q} (eg : (uP O D Empty k).map g = plain Q Empty.elim)
    (s : B →ₐ[O] R) (es : Q.map s = P.sub c k) (I : Ideal R) : (I.comap s).comap g = (I.comap f).comap (((uP O D Empty n).sub c k).hom O) := by
  refine congrArg (fun f : _ →ₐ[O] R => I.comap f) (hom_ext (f.comp (((uP O D Empty n).sub c k).hom O)) (s.comp g) ?_).symm
  rw [map_comp, map_comp, eg, map_plain, es, plain_sub h, ← e, Pl.map_hom (Pl.sub_mem Pl.uP_mem' h)]
  exact Pl.sub_map f.toRingHom ⟨l.1⟩ _
end

theorem flag_le : Cond.all O n {} S ≤ 𝔠.all O n S := sup_le_sup_left (le_sup_right.trans (f_ideal map_plainToLadder).le) _
theorem empty_cond_ideal_le : Cond.ideal O {} (uP O D Empty n).toLoc ≤ 𝔠.ideal O (uP O D Empty n).toLoc := le_sup_right.trans (f_ideal map_toK_eq_plain).le

theorem lifts_summand (l : Lifts 𝔶 𝔭) (h : c + k ≤ n) : Lifts (summand 𝔶 c k) (𝔭.comap (((uP O D Empty n).sub c k).hom O)) :=
  (f_sub map_plainToLadder h map_plainToLadder _ (map_subMap h) 𝔶).trans ((congrArg _ l).trans
    (f_sub map_toK_eq_plain h map_toK_eq_plain _ (congrArg Pl.toSol (Pl.map_hom (Pl.sub_mem Pl.uP_mem' h))) 𝔭).symm)

theorem plainToLadder_data : (plainToLadder O D n).comp ((uP O D Empty n).dat.hom O) = data O D.K n := by
  refine (Dat.hom_map _).symm.trans (congrArg (Dat.hom O) ?_)
  refine (congrArg (Dat.map (plainToLadder O D n)) (Dat.map_hom (RankInduction₂.Rep.dat_mem (P := (uP O D Empty n).toSol) fun a => Pl.uP_mem' (.inl a)))).trans ?_
  exact (Sol.dat_map _ (plainToLadder O D n).toRingHom).symm.trans (congrArg (·.dat) (map_plainToLadder (O := O) (D := D) (n := n)))

variable (S) in
structure IsLift (s : 𝒰 O D.K n →ₐ[O] R) (f : PlainUniversalRing O D Empty n →ₐ[O] R) : Prop where
  loc : IsLocalHom s
  le : Cond.all O n {} S ≤ ker s
  eq : s.comp (plainToLadder O D n) = f

theorem IsLift.map {s : 𝒰 O D.K n →ₐ[O] B} {f} (h : IsLift S s f) (φ : B →ₐ[O] R) [IsLocalHom φ] : IsLift S (φ.comp s) (φ.comp f) :=
  have := h.loc; ⟨inferInstance, fun _ m => (congrArg φ (h.le m)).trans (map_zero φ), congrArg φ.comp h.eq⟩

variable (O) in
def cen (b : Fin m → D.K.G) (i : (Fin m ⊕ WildPrime D.K) × Fin n) : 𝒰 O D.K n := (Sum.elim ((uS O D.K n).x ∘ b) (uS O D.K n).j i.1).e i.2

variable (S 𝔞) in
def Good : Prop := ∃ 𝔓 ≤ 𝔞, 𝔓.IsPrime ∧ conditionSolutionIdeal O 0 D.K.G {} S ≤ 𝔓 ∧ ∀ j, (uP O D Empty n).t j ∉ 𝔓

theorem Good.mono (h : Good S 𝔞) (l : 𝔞 ≤ 𝔭) : Good S 𝔭 := h.imp fun _ h => ⟨h.1.trans l, h.2⟩

include p in
theorem exists_quot {I J : Ideal (Ser O σ)} (_ : IsCNL (_ ⧸ I)) (l : I ≤ J) (ne : J ≠ ⊤) : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (π : Ser O σ →ₐ[O] B),
    IsLocalHom π ∧ ker π = J ∧ (J.IsPrime → IsDomain B) ∧
      ∀ {R : Type} [CommRing R] [Algebra O R] (f : Ser O σ →ₐ[O] R) [IsLocalHom f], J ≤ ker f → ∃ φ : B →ₐ[O] R, IsLocalHom φ ∧ φ.comp π = f :=
  have := Fact.mk ne; have := Ideal.Quotient.nontrivial_iff.2 ne
  ⟨_, _, _, isCNL_of_surjective_of_nontrivial _ (Ideal.Quotient.factor_surjective l), Ideal.Quotient.mkₐ O J, RankInduction₂.Rep.localMkₐ, Ideal.mk_ker, fun _ => inferInstance,
    fun f _ l => ⟨Ideal.Quotient.liftₐ J f l, ⟨Ideal.Quotient.mk_surjective.forall.2 fun x u => (u.of_map f x).map _⟩, rfl⟩⟩

variable [IsCNL R] [IsCNL B] {b : Fin m → D.K.G}

variable (O B ι) in
theorem exists_disc [Finite ι] : ∃ (C : Type) (_ : CommRing C) (_ : Algebra O C) (_ : IsCNL C) (i : B →ₐ[O] C) (X : ι → C), IsLocalHom i ∧ Injective i ∧
    (IsDomain B → IsDomain C) ∧ (∀ a, X a ∈ maximalIdeal C) ∧ ∀ {R : Type} [CommRing R] [Algebra O R] [IsCNL R] (φ : B →ₐ[O] R) [IsLocalHom φ] (z : ι → R),
      (∀ a, z a ∈ maximalIdeal R) → ∃ σ : C →ₐ[O] R, IsLocalHom σ ∧ σ.comp i = φ ∧ ∀ a, σ (X a) = z a := by
  refine ⟨MvPowerSeries ι B, inferInstance, inferInstance, {}, IsScalarTower.toAlgHom .., .X, ⟨fun a u => u.map MvPowerSeries.constantCoeff⟩, MvPowerSeries.C_injective,
    fun _ => NoZeroDivisors.to_isDomain _, fun a u => by simpa using u.map MvPowerSeries.constantCoeff, fun {R} _ _ _ φ _ z h => ?_⟩
  let := φ.toRingHom.toAlgebra
  obtain ⟨σ, e⟩ := exists_eval (R := B) _ z h
  have k := Iwasawa.Adic.series_ext ⊥ (F := (residue R).comp (φ.toRingHom.comp MvPowerSeries.constantCoeff)) (F' := (residue R).comp σ.toRingHom) (by simp)
    (fun a => congrArg (residue R) (σ.commutes a).symm) fun a => by simp [e, (residue_eq_zero_iff _).2 (h a)]
  exact ⟨⟨σ.toRingHom, fun c => (congrArg σ (IsScalarTower.algebraMap_apply O B (MvPowerSeries ι B) c)).trans ((σ.commutes _).trans (φ.commutes c))⟩, ⟨fun a u => MvPowerSeries.isUnit_iff_constantCoeff.2 (.of_map φ _ (.of_map (residue R) _
    ((congrArg (fun F => IsUnit (F a)) k).mpr (u.map (residue R)))))⟩, AlgHom.ext σ.commutes, e⟩

theorem p_mem (f : Ser O σ →ₐ[O] R) [IsLocalHom f] : (p : R) ∈ maximalIdeal R := fun u => IsScal.p_mem ((local_alg f).1 p (by simpa using u))
theorem std_zero_G : Std D (0 : Exp Empty n) D.K.G := ⟨isAssociativeExponents_zero, .inl rfl⟩

theorem IsBasis.lift_ext (h : IsBasis S b) {s s' : 𝒰 O D.K n →ₐ[O] R} {f} (l : IsLift S s f) (l' : IsLift S s' f) (e : ∀ i, s (cen O b i) = s' (cen O b i)) : s = s' := by
  have := l.loc; have := l'.loc; have := local_alg s
  have k {s : 𝒰 O D.K n →ₐ[O] R} (l : IsLift S s f) : ∃ P : Sol D.K n R, P.hom O = s ∧ IsSol S P ∧ (∀ a, P.co a ∈ maximalIdeal R) ∧ plain P Empty.elim = (uP O D Empty n).map f ∧
      (∀ (v : WildPrime D.K) (g : Dec v.1), ↑g ∈ Tors v.1 → (P.c v g).e = 0) ∧ ∀ i, s (cen O b i) = (Sum.elim (P.x ∘ b) P.j i.1).e i.2 :=
    have := l.loc
    ⟨_, Sol.hom_map s, (sols_le_ker s).1 (le_sup_left.trans l.le), fun a => by rw [RankInduction₂.Rep.sol_co_map]; exact fun u => RankInduction₂.Rep.universalSolution_coord_mem_maximalIdeal a (u.of_map s _),
      by rw [← l.eq, map_comp, map_plainToLadder, map_plain], fun v g m => funext fun j => l.le (Ideal.mem_sup_right (Cond.Eqn.mem (.tors v g j m))), by rintro ⟨_ | _, _⟩ <;> rfl⟩
  obtain ⟨Q, rfl, sQ, -, pQ, tQ, cQ⟩ := k l
  obtain ⟨P, rfl, sP, mem, pP, tP, cP⟩ := k l'
  simp only [cQ, cP] at e
  have pl := pQ.trans pP.symm
  have j : Q.j = P.j := funext fun v => El.ext (congrArg (fun P => (P.j v).y) pl :) (funext fun j => e (.inr v, j))
  obtain ⟨x, c⟩ := h.unique (p_mem (P.hom O)) sP sQ mem (congrArg (·.t) pl :) j (fun g => (congrArg (fun P => (P.x g).y) pl :)) (fun i j => e (.inl i, j))
    fun v g m => El.ext (congrArg (fun P => (P.c v g).y) pl :) ((tQ v g m).trans (tP v g m).symm)
  exact congrArg _ (Sol.ext (congrArg (·.w) pl :) (congrArg (·.δ) pl :) (congrArg (·.t) pl :) c x (congrArg (·.η) pl :) j)

theorem IsBasis.exists_lift (h : IsBasis S b) (f : PlainUniversalRing O D Empty n →ₐ[O] R) [IsLocalHom f] (g : Good S (ker f)) (z : _ → R) (hz : ∀ i, z i ∈ maximalIdeal R) :
    ∃ s, IsLift S s f ∧ ∀ i, s (cen O b i) = z i := by
  obtain ⟨𝔓, le, q, ge, ne⟩ := g
  obtain ⟨B, _, _, _, π, _, rfl, dom, univ⟩ := exists_quot std_zero_G.isCNL_quotient_plainSolutionIdeal₂ (le_sup_left.trans ge) q.ne_top
  obtain ⟨C, _, _, _, i, X, _, inj, dom', mX, ev⟩ := exists_disc O B ((Fin m ⊕ WildPrime D.K) × Fin n)
  obtain ⟨φ, _, rfl⟩ := univ f le
  obtain ⟨σ, _, rfl, eX⟩ := ev φ z hz
  have := dom' (dom q); have := local_alg (i.comp π)
  have ge : conditionSolutionIdeal O 0 D.K.G {} S ≤ ker (i.comp π) := fun _ m => (congrArg i (ge m)).trans (map_zero i)
  have eq {r} (h : Cond.Eqn O {} (uP O D Empty n).toLoc r) : i.comp π r = 0 := ge (Ideal.mem_sup_right h.mem)
  obtain ⟨Q, sol, mem, pl, tor, co⟩ := h.exists_sol (p_mem (i.comp π)) ((std_zero_G.plainSolutionIdeal_le _).1 (le_sup_left.trans ge)) (Pl.uP_mem _) (fun j => (map_ne_zero_iff i inj).2 (ne j))
    (fun v g i k o => eq (.tri v g i k o)) (fun v g k => (RingHom.sub_mem_ker_iff (i.comp π)).1 (eq (.chr v g k))) (curry X) fun _ _ => mX _
  have loc := (Ser.isLocalHom_iff (Q.hom O)).2 fun a => by rw [Sol.hom, Ser.ev_X mem]; exact mem a
  have e := Sol.map_hom (O := O) mem
  generalize Q.hom O = s at e loc
  subst e
  have e := hom_ext (s.comp (plainToLadder O D n)) (i.comp π) (by rw [← pl, map_comp, map_plainToLadder, map_plain])
  refine ⟨_, IsLift.map ⟨loc, sup_le ((sols_le_ker s).2 sol) (Ideal.span_le.2 fun r h => ?_), e⟩ σ, fun a => .trans (congrArg σ (.trans ?_ (congrFun (co a.1) a.2))) (eX a)⟩
  · cases h with
    | w => exact (congrArg (·.w) pl).trans (eq .w)
    | tri v g i k o => exact (congrArg (fun P => (P.c v g).y i k) pl).trans (eq (.tri v g i k o))
    | chr v g k => exact (map_sub s ..).trans ((congrArg (fun P => (P.c v g).y k k - P.δ v g k) pl).trans ((map_sub (i.comp π) ..).symm.trans (eq (.chr v g k))))
    | tors v g j m => exact congrFun (tor v g m) j
    | wt _ _ _ _ h => cases h
    | cut _ _ _ _ h => exact h.elim fun _ h => h.1.elim
    | _ => exact False.elim ‹_›
  · obtain ⟨_ | _, _⟩ := a <;> rfl

variable (S) in
def Based : Prop := ∃ (m : ℕ) (b : Fin m → D.K.G), IsBasis S b

theorem far_based : ∀ᶠ S in far A, Based S := by
  filter_upwards [far_L1, far_isLevel] with S l d
  have v : D.E.v ∈ D.E.P := ⟨1, one_mem _, one_smul ..⟩
  have w := (D.E.smul_mem_conjugatePlaces_iff (g := complexConjugation p) (by simpa using D.E.complex 1)).2 v
  exact exists_basis (Fld.Lev.Full.ample ⟨⟨_, v, D.f1 _ D.E.v_mem⟩, ⟨_, w, D.f1 _ w.1⟩, l⟩) d.2

theorem Based.family (h : Based S) [IsDomain B] (f : PlainUniversalRing O D Empty n →ₐ[O] B) [IsLocalHom f] (g : Good S (ker f)) :
    ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra O C) (i : B →ₐ[O] C) (s : _), Injective i ∧ IsLift S s (i.comp f) ∧
      ∀ {R : Type} [CommRing R] [Algebra O R] [IsCNL R] (φ : B →ₐ[O] R) [IsLocalHom φ] (s'), IsLift S s' (φ.comp f) → ∃ σ : C →ₐ[O] R, σ.comp s = s' ∧ σ.comp i = φ := by
  obtain ⟨m, b, h⟩ := h
  obtain ⟨C, _, _, _, i, X, _, inj, dom, mX, ev⟩ := exists_disc O B ((Fin m ⊕ WildPrime D.K) × Fin n)
  obtain ⟨s, l, e⟩ := h.exists_lift (i.comp f) (g.mono fun _ m => (congrArg i m).trans (map_zero i)) X mX
  refine ⟨C, _, dom ‹_›, _, i, s, inj, l, fun φ _ s' l' => ?_⟩
  obtain ⟨σ, _, rfl, eX⟩ := ev φ (s' ∘ cen O b) (by rintro ⟨_ | _, _⟩ u <;> exact Ser.X_mem _ (l'.loc.1 _ u))
  exact ⟨σ, h.lift_ext (l.map σ) l' fun a => (congrArg σ (e a)).trans (eX a), rfl⟩

variable (S 𝔞) in
def lifts : Ideal (𝒰 O D.K n) := Cond.all O n {} S ⊔ 𝔞.map (plainToLadder O D n)

theorem lifts_le : lifts S 𝔞 ≤ 𝔶 ↔ Cond.all O n {} S ≤ 𝔶 ∧ 𝔞 ≤ 𝔶.comap (plainToLadder O D n) := by rw [lifts, sup_le_iff, Ideal.map_le_iff_le_comap]

theorem all_le (h : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ 𝔞) : 𝔠.all O n S ≤ lifts S 𝔞 := sup_le (le_sup_left.trans le_sup_left) <| (f_ideal map_plainToLadder).ge.trans <|
  sup_le (le_sup_of_le_right (Ideal.map_mono (le_sup_right.trans h))) (le_sup_right.trans le_sup_left)

theorem Based.prime (h : Based S) (q : 𝔞.IsPrime) (g : Good S 𝔞) : (lifts S 𝔞).IsPrime ∧ (lifts S 𝔞).comap (plainToLadder O D n) = 𝔞 := by
  obtain ⟨B, _, _, _, π, _, rfl, dom, univ⟩ := exists_quot (std_zero_G.isCNL_quotient_plainSolutionIdeal₂ (S := S)) (g.elim fun _ h => le_sup_left.trans (h.2.2.1.trans h.1)) q.ne_top
  have := dom q
  obtain ⟨C, _, _, _, i, s, inj, l, ev⟩ := h.family π g
  have e : (ker s).comap (plainToLadder O D n) = ker π := Ideal.ext fun a => (AlgHom.congr_fun l.eq a).congr_left.trans (map_eq_zero_iff i inj)
  have le := lifts_le.2 ⟨l.le, e.ge⟩
  obtain ⟨R, _, _, _, s', loc, k, -⟩ := exists_quot (I := sols O n S) inferInstance (le_sup_left.trans le_sup_left) (ne_top_of_le_ne_top (RingHom.ker_ne_top s) le)
  obtain ⟨φ, _, c⟩ := univ (s'.comp (plainToLadder O D n)) (lifts_le.1 k.ge).2
  obtain ⟨σ, rfl, -⟩ := ev φ s' ⟨loc, (lifts_le.1 k.ge).1, c.symm⟩
  rw [le.antisymm fun a m => k.le ((congrArg σ m).trans (map_zero σ))]
  exact ⟨RingHom.ker_isPrime s, e⟩

theorem flag_core : Cond.all O n {} S ≤ core O n D S := flag_le.trans le_sup_left

theorem Based.nice (h : Based S) (U : IsUnobstructed₃ 𝔶 S) (v : 𝔠.Valid n) (q : 𝔞.IsPrime) (g : Good S 𝔞) (ge : conditionSolutionIdeal O 0 D.K.G 𝔠 S ≤ 𝔞) (q' : 𝔭.IsPrime) (l : 𝔞 ≤ 𝔭)
    (dg : conditionSolutionIdeal O 0 D.K.G 𝔠.diag S ≤ 𝔭) (le : 𝔭 ≤ 𝔶.comap (plainToLadder O D n)) (av : (uP O D Empty n).Avoids O 1 𝔭) : Nice (𝔠.locus 𝔶 S) (lifts S 𝔞) 𝔶 := by
  obtain ⟨q, -⟩ := h.prime q g
  obtain ⟨q', e⟩ := h.prime q' (g.mono l)
  rw [← e, f_avoids map_plainToLadder] at av
  have l : lifts S 𝔞 ≤ lifts S 𝔭 := sup_le_sup_left (Ideal.map_mono l) _
  have le := lifts_le.2 ⟨flag_core.trans U.ge, le⟩
  have a : 𝔠.At 𝔶 := ⟨v, le_sup_right.trans ((all_le ge).trans (l.trans le))⟩
  exact ⟨q, (U.sat_eq a ⟨q', (U.locus_le_diag a).trans (sat_le q' (all_le dg) le), le, av⟩).ge.trans (sat_le q (all_le ge) l), l.trans le,
    fun v _ _ n => (av v n).imp fun _ => mt (l ·)⟩

end ArtinAllFields.EF.LocalAtP.JetLifting
