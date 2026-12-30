import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Truncation
import Gln.ArtinConjecture.AllFields.BaseChange.FormalExpansion.WeierstrassRemainder
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
noncomputable section
namespace ArtinAllFields.EF.MC.ThinLocus
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP IsLocalRing Function
variable {p n : ℕ} [Fact p.Prime] {O A B σ : Type} [CommRing O] [CommRing A] [CommRing B] {D : Setting p} {S : D.K.Lev}

scoped instance isCompleteNoetherianLocal_padicInt : IsCNL ℤ_[p] := {}

theorem exists_factor {R : Type} [CommRing R] {π : R →+* A} (s : Surjective π) (g : R →+* B) (h : RingHom.ker π ≤ RingHom.ker g) :
    ∃ φ : A →+* B, ∀ x, φ (π x) = g x := ⟨_, RingHom.liftOfSurjective_comp_apply π s ⟨g, h⟩⟩

theorem min_comap {π : A →+* B} (s : Surjective π) {𝔮 : Ideal B} : 𝔮.comap π ∈ (RingHom.ker π).minimalPrimes ↔ 𝔮 ∈ minimalPrimes B := by
  rw [RingHom.ker, Ideal.comap_minimalPrimes_eq_of_surjective s]
  exact (Ideal.comap_injective_of_surjective π s).mem_set_image

theorem dim_comap {π : A →+* B} (s : Surjective π) (𝔮 : Ideal B) : ringKrullDim (A ⧸ 𝔮.comap π) = ringKrullDim (B ⧸ 𝔮) :=
  ringKrullDim_eq_of_ringEquiv (.ofBijective (Ideal.quotientMap 𝔮 π le_rfl) ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective s⟩)

theorem flat_min [IsRegularLocalRing A] [IsRegularLocalRing B] {m : A →+* B} (fl : m.Flat) (d : ringKrullDim A = ringKrullDim B) {I : Ideal A} {Q}
    (h : Q ∈ (I.map m).minimalPrimes) : Q.comap m ∈ I.minimalPrimes ∧ ringKrullDim (A ⧸ Q.comap m) = ringKrullDim (B ⧸ Q) := by
  algebraize [m]
  have q := h.1.1
  have le := Ideal.map_le_iff_le_comap.1 h.1.2
  have : Q.LiesOver (Q.comap m) := ⟨rfl⟩
  refine ⟨⟨⟨inferInstance, le⟩, fun P ⟨_, a⟩ b => ?_⟩, ?_⟩
  · obtain ⟨P, l, q, ⟨rfl⟩⟩ := Ideal.exists_ideal_le_liesOver_of_le Q b
    exact Ideal.comap_mono (h.2 ⟨q, Ideal.map_le_iff_le_comap.2 a⟩ l)
  have e := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (Q.comap m) Q
  have z : Q.map (Ideal.Quotient.mk ((Q.comap m).map m)) ∈ minimalPrimes _ := by
    rw [← min_comap Ideal.Quotient.mk_surjective, Ideal.comap_map_mk Ideal.map_comap_le, Ideal.mk_ker]
    exact ⟨⟨q, Ideal.map_comap_le⟩, fun P a => h.2 ⟨a.1, (Ideal.map_mono le).trans a.2⟩⟩
  have := z.1.1
  replace e := e.trans ((congrArg (_ + ·) (Ideal.height_eq_zero_iff.2 z)).trans (add_zero _))
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ A
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ B
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (Q.height_ne_top q.ne_top)
  rw [← IsCM.height_add_dim q.ne_top, ← IsCM.height_add_dim (q.comap m).ne_top, ← e, ← hk] at d
  exact ENat.WithBot.natCast_add_cancel.1 d

theorem flat_mvPowerSeries_map_padicInt [IsScal p O] [Finite σ] : (MvPowerSeries.map (σ := σ) (padicIntHom p O)).Flat := by
  refine BaseChange₃.FormalExpansion.flat_map ?_
  let := (padicIntHom p O).toAlgebra
  have : FaithfulSMul ℤ_[p] O := (faithfulSMul_iff_algebraMap_injective ..).2 ((injective_iff_map_eq_zero _).2 fun a e => by_contra fun ne => by
    rw [PadicInt.unitCoeff_spec ne, map_mul, map_pow, map_natCast] at e
    exact mul_ne_zero ((Units.isUnit _).map _).ne_zero (pow_ne_zero _ (NeZero.ne (p : O))) e)
  exact inferInstanceAs (Module.Flat ℤ_[p] O)

variable [IsCNL A] [IsCNL B]

theorem isLocalHom_of_padicInt [PComplete p B] (f : ℤ_[p] →+* B) : IsLocalHom f := ⟨fun a u => notMem_maximalIdeal.1 fun m => by
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at m
  exact PComplete.mem_maximalIdeal p B (isUnit_of_dvd_unit (by simpa using map_dvd f m) u)⟩

variable (S) in
structure Good (P : Pl D Empty n B) : Prop where
  small : ∀ c, P.co c ∈ maximalIdeal B
  pl : IsPlainSolution 0 D.F B S P
  w : P.w = 0
  tri : ∀ v g, (P.c v g).y ∈ tri n B (up v.1)
  chr : ∀ v g i, (P.c v g).y i i = P.δ v g i

theorem Good.map {P : Pl D Empty n A} (h : Good S P) (f : A →+* B) [IsLocalHom f] : Good S (P.map f) :=
  ⟨fun c => by rw [Pl.co_map]; exact map_nonunit f _ (h.small c), h.pl.map isAssociativeExponents_zero f (·.localHom _) (isAssociativeExponents_zero.units h.small).j,
    (congrArg f h.w).trans (map_zero f), fun v g i k o => (congrArg f (h.tri v g i k o)).trans (map_zero f), fun v g i => congrArg f (h.chr v g i)⟩

theorem series_ext [Finite σ] (F G : MvPowerSeries σ O →+* B) (m : ∀ i, F (.X i) ∈ maximalIdeal B) (c : ∀ a, G (algebraMap O _ a) = F (algebraMap O _ a))
    (x : ∀ i, F (.X i) = G (.X i)) (r) : F r = G r :=
  let := (F.comp (algebraMap O _)).toAlgebra
  DFunLike.congr_fun (SerAux.alg_ext (maximalIdeal B) (F := ⟨F, fun _ => rfl⟩) (G := ⟨G, c⟩) m x) r

section
variable [IsCNL O] [PComplete p O] [Algebra O A]

theorem ser_ext (F G : Ser O σ →+* B) [i : IsLocalHom F] (c : ∀ a, G (algebraMap O _ a) = F (algebraMap O _ a))
    (x : ∀ i, F (Ser.X O i) = G (Ser.X O i)) (r) : F r = G r := by
  let := (F.comp (algebraMap O _)).toAlgebra
  have : IsLocalHom (algebraMap O B) := ⟨fun a u => AnalyticLocalRing.loc.1 a (i.1 _ u)⟩
  have : IsLocalHom (⟨F, fun _ => rfl⟩ : _ →ₐ[O] B) := ⟨i.1⟩
  exact DFunLike.congr_fun (Ser.hom_ext (O := O) ⟨F, fun _ => rfl⟩ ⟨G, c⟩ x) r

theorem co_uP (f : PlainUniversalRing O D Empty n →ₐ[O] A) (c) : ((uP O D Empty n).map f).co c = f (Ser.X O c) := by rw [Pl.co_map, uP, Pl.co_of]

theorem local_onto {f : Ser O σ →ₐ[O] A} (s : Surjective f) : IsLocalHom f := ⟨(IsLocalHom.of_surjective f.toRingHom s).1⟩
theorem local_alg (f : Ser O σ →ₐ[O] A) [IsLocalHom f] : IsLocalHom (algebraMap O A) :=
  ⟨fun a h => (AnalyticLocalRing.loc (O := O) (B := Ser O σ)).1 a (.of_map f _ (by rwa [f.commutes]))⟩
theorem complete (f : O →+* B) [IsLocalHom f] : PComplete p B :=
  .of_mem (maximalIdeal B) (by simpa using map_nonunit f _ (PComplete.mem_maximalIdeal p O))

theorem good_iff (f : PlainUniversalRing O D Empty n →ₐ[O] A) [IsLocalHom f] : conditionSolutionIdeal O 0 D.F {} S ≤ RingHom.ker f ↔ Good S ((uP O D Empty n).map f) := by
  have m := Cut.uP_mem f
  rw [conditionSolutionIdeal, sup_le_iff, Cut.plainSolutionIdeal_def isAssociativeExponents_zero, (Cut.problem O S (H := D.F) isAssociativeExponents_zero D.K_le_F).le_ker, Cond.ideal, Ideal.span_le]
  refine ⟨fun ⟨a, b⟩ => ⟨m, a (isAssociativeExponents_zero.units m), b Cond.Eqn.w, fun v g i k o => b (Cond.Eqn.tri v g i k o),
    fun v g i => (RingHom.sub_mem_ker_iff f).1 (b (Cond.Eqn.chr v g i))⟩, fun h => ⟨fun _ => h.pl, fun r e => ?_⟩⟩
  cases e with
  | w => exact h.w
  | tri v g i k o => exact h.tri v g i k o
  | chr v g i => exact (RingHom.sub_mem_ker_iff f).2 (h.chr v g i)
  | tors v g j _ => exact congrFun (h.pl.c_e v g) j
  | cut v g i k a => simp [Across] at a
  | _ => contradiction

variable (S) in
structure IsUniv (f : PlainUniversalRing O D Empty n →ₐ[O] A) : Prop where
  onto : Surjective f
  ker : RingHom.ker f = conditionSolutionIdeal O 0 D.F {} S
  pres : ∃ (m : ℕ) (π : MvPowerSeries (Fin m) O →+* A), Surjective π

theorem exists_pres {I J : Ideal (Ser O σ)} (c : IsCNL (_ ⧸ I)) (l : I ≤ J) (ne : J ≠ ⊤) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (_ : Algebra O A) (f : Ser O σ →ₐ[O] A), Surjective f ∧ RingHom.ker f = J ∧
      ∃ (m : ℕ) (π : MvPowerSeries (Fin m) O →+* A), Surjective π := by
  have := Smo.isCompleteNoetherianLocal_quotient_of_le l (le_maximalIdeal ne) inferInstance
  obtain ⟨m, π, s, -⟩ := Smo.pres (f := Algebra.ofId O (Ser O σ)) (I := J) bot_le
  refine ⟨_, _, this, _, Ideal.Quotient.mkₐ O J, Ideal.Quotient.mk_surjective, Ideal.mk_ker, m, π.comp (MvPowerSeries.map (Ideal.Quotient.mk ⊥)), s.forall.2 fun x => ?_⟩
  choose y e using fun d => Ideal.Quotient.mk_surjective (MvPowerSeries.coeff d x)
  exact ⟨y, congrArg π (MvPowerSeries.ext e)⟩

theorem plainSolutionIdeal_le_pall : plainSolutionIdeal O (0 : Exp Empty n) D.F S ≤ conditionSolutionIdeal O 0 D.F {} S := by rw [conditionSolutionIdeal]; exact le_sup_left

theorem pall_ne_top : conditionSolutionIdeal O (0 : Exp Empty n) D.F {} S ≠ ⊤ := by
  have : IsLocalHom (Ser.const O : PlainUniversalRing O D Empty n →ₐ[O] O) := ⟨fun _ => SerAux.isUnit_iff.2⟩
  exact ne_top_of_le_ne_top (RingHom.ker_ne_top _) ((good_iff (S := S) (Ser.const O : PlainUniversalRing O D Empty n →ₐ[O] O)).2 (by
    simp only [uP, Pl.map_of, SerAux.const_X]
    refine ⟨by simp [Pl.co_of], .zero isAssociativeExponents_zero, rfl, fun v g i k o => ?_, ?_⟩
    · have : i ≠ k := by rintro rfl; simp [Out] at o
      simp [Pl.of, Sol.of, Loc.of, ElementCoordinate.of, this]
    · simp [Pl.of, Sol.of, Loc.of, ElementCoordinate.of, Par.of]))

variable (n O S) in
theorem isCNL_quotient_plainSolutionIdeal : IsCNL (PlainUniversalRing O D Empty n ⧸ plainSolutionIdeal O 0 D.F S) := by rw [Cut.plainSolutionIdeal_def isAssociativeExponents_zero]; exact (Cut.problem O S isAssociativeExponents_zero D.K_le_F).universal.1

variable (n O S) in
theorem exists_univ : ∃ (A : Type) (_ : CommRing A) (_ : IsCNL A) (_ : Algebra O A) (f : PlainUniversalRing O D Empty n →ₐ[O] A), IsUniv S f := by
  obtain ⟨A, _, c, _, f, s, k, π⟩ := exists_pres (isCNL_quotient_plainSolutionIdeal n O S) plainSolutionIdeal_le_pall pall_ne_top
  exact ⟨A, _, c, _, f, s, k, π⟩

variable {f : PlainUniversalRing O D Empty n →ₐ[O] A} (U : IsUniv S f)
include U

theorem IsUniv.good : Good S ((uP O D Empty n).map f) := have := local_onto U.onto; (good_iff f).1 U.ker.ge

theorem IsUniv.lift (g : O →+* B) (l : IsLocalHom g) {P : Pl D Empty n B} (h : Good S P) :
    ∃ φ : A →+* B, IsLocalHom φ ∧ (∀ a, φ (algebraMap O A a) = g a) ∧ ∀ c, φ (f (Ser.X O c)) = P.co c := by
  let := g.toAlgebra
  have : IsLocalHom (algebraMap O B) := l
  obtain ⟨F, hF⟩ := AnalyticLocalRing.ex (O := O) _ h.small
  have l := (Ser.isLocalHom_iff F).2 fun c => hF c ▸ h.small c
  obtain ⟨φ, (e : ∀ x, φ (f x) = F x)⟩ := exists_factor (π := f.toRingHom) U.onto F.toRingHom
    (U.ker.le.trans ((good_iff F).2 (by rwa [Pl.co_inj.2 fun c => (co_uP F c).trans (hF c)])))
  exact ⟨φ, ⟨U.onto.forall.2 fun x u => (l.1 x (e x ▸ u)).map f⟩, fun a => by rw [← f.commutes, e]; exact F.commutes a, fun c => (e _).trans (hF c)⟩
end

variable [IsScal p O] [Algebra ℤ_[p] A] [Algebra O B] {f₀ : PlainUniversalRing ℤ_[p] D Empty n →ₐ[ℤ_[p]] A} {f : PlainUniversalRing O D Empty n →ₐ[O] B}

theorem IsUniv.base (U₀ : IsUniv S f₀) (U : IsUniv S f) [Finite σ] {π₀ : MvPowerSeries σ ℤ_[p] →+* A} (s : Surjective π₀) :
    ∃ (φ : A →+* B) (π : MvPowerSeries σ O →+* B), (∀ c, φ (f₀ (Ser.X _ c)) = f (Ser.X _ c)) ∧ Surjective π ∧
      π.comp (MvPowerSeries.map (padicIntHom p O)) = φ.comp π₀ ∧ RingHom.ker π = (RingHom.ker π₀).map (MvPowerSeries.map (padicIntHom p O)) := by
  have := local_onto U.onto
  have := local_alg f
  have := complete (p := p) (algebraMap O B)
  have := IsLocalHom.of_surjective π₀ s
  have := IsLocalHom.of_surjective f.toRingHom U.onto
  have := IsLocalHom.of_surjective f₀.toRingHom U₀.onto
  have un {C R : Type} [CommRing C] [PComplete p C] [CommRing R] [Algebra ℤ_[p] R] (a b : R →+* C) (x) : a (algebraMap ℤ_[p] R x) = b (algebraMap ℤ_[p] R x) :=
    DFunLike.congr_fun ((padicIntHom_unique (a.comp (algebraMap ℤ_[p] R))).trans (padicIntHom_unique (b.comp (algebraMap ℤ_[p] R))).symm) x
  obtain ⟨φ, _, -, hφ⟩ := U₀.lift (padicIntHom p B) (isLocalHom_of_padicInt _) U.good
  simp only [co_uP] at hφ
  have sm (i) : φ.comp π₀ (.X i) ∈ maximalIdeal B := map_nonunit _ _ fun u => by simpa using u.map MvPowerSeries.constantCoeff
  obtain ⟨π, hπ⟩ := CA.exists_eval (R := O) _ _ sm
  have comm : ∀ r, φ (π₀ r) = π (MvPowerSeries.map (padicIntHom p O) r) :=
    series_ext (φ.comp π₀) (π.toRingHom.comp (MvPowerSeries.map (padicIntHom p O))) sm (un _ _) (by simp [hπ])
  obtain ⟨C, _, q, sq, kq⟩ : ∃ (C : Type) (_ : CommRing C) (q : MvPowerSeries σ O →+* C), Surjective q ∧
      RingHom.ker q = (RingHom.ker π₀).map (MvPowerSeries.map (padicIntHom p O)) := ⟨_, _, _, Ideal.Quotient.mk_surjective, Ideal.mk_ker⟩
  have le : RingHom.ker q ≤ RingHom.ker π.toRingHom := kq.trans_le (Ideal.map_le_iff_le_comap.2 fun x (z : π₀ x = 0) => by simp [← comm, z])
  obtain ⟨ρ, (hρ : ∀ x, _ = π x)⟩ := exists_factor sq _ le
  have := ρ.domain_nontrivial
  have := isCNL_of_surjective_of_nontrivial q sq
  obtain ⟨ψ, hψ⟩ := exists_factor s (q.comp (MvPowerSeries.map (padicIntHom p O))) (Ideal.map_le_iff_le_comap.1 kq.ge :)
  have ρψ : ∀ x, ρ (ψ x) = φ x := s.forall.2 (by simp [hψ, hρ, comm])
  have : IsLocalHom ψ := ⟨fun x u => .of_map φ x (ρψ x ▸ u.map ρ)⟩
  have l : IsLocalHom (q.comp (algebraMap O _)) := ⟨fun x u => .of_map (algebraMap O B) x (by rw [← π.commutes, ← hρ]; exact u.map ρ)⟩
  have := complete (p := p) (q.comp (algebraMap O _))
  obtain ⟨θ, _, θc, θx⟩ := U.lift _ l (U₀.good.map ψ)
  replace θx (c) : θ (f (Ser.X _ c)) = ψ (f₀ (Ser.X _ c)) := by rw [θx, Pl.co_map, co_uP]
  have θφ : ∀ x, ψ x = θ (φ x) := U₀.onto.forall.2 (ser_ext (ψ.comp f₀.toRingHom) (θ.comp (φ.comp f₀.toRingHom)) (un _ _) fun c => by simp [hφ, θx])
  have ρθ : ∀ x, x = ρ (θ x) := U.onto.forall.2 (ser_ext f.toRingHom (ρ.comp (θ.comp f.toRingHom)) (by simp [θc, hρ]) fun c => by simp [θx, ρψ, hφ])
  have θπ := series_ext (θ.comp π.toRingHom) q (fun i => map_nonunit θ (π _) (hπ i ▸ sm i)) (by simp [θc]) (by simp [hπ, ← θφ, hψ])
  exact ⟨φ, π.toRingHom, hφ, fun x => (sq (θ x)).imp fun y e => (hρ y).symm.trans (by rw [e, ← ρθ]), RingHom.ext fun r => (comm r).symm,
    (le.antisymm' fun x (z : π x = 0) => by simp [← θπ, z]).trans kq⟩

theorem IsUniv.components (U₀ : IsUniv S f₀) (U : IsUniv S f) : ∃ φ : A →+* B, (∀ c, φ (f₀ (Ser.X _ c)) = f (Ser.X _ c)) ∧
    ∀ 𝔮 ∈ minimalPrimes B, 𝔮.comap φ ∈ minimalPrimes A ∧ ringKrullDim (A ⧸ 𝔮.comap φ) = ringKrullDim (B ⧸ 𝔮) := by
  obtain ⟨m, π₀, s₀⟩ := U₀.pres
  obtain ⟨φ, π, x, s, c, k⟩ := U₀.base U s₀
  refine ⟨φ, x, fun 𝔮 h => ?_⟩
  rw [← min_comap s, k] at h
  have := flat_min flat_mvPowerSeries_map_padicInt (by simp only [CA.ringKrullDim_mvPowerSeries, IsDiscreteValuationRing.ringKrullDim_eq_one]) h
  rwa [Ideal.comap_comap, c, ← Ideal.comap_comap, min_comap s₀, dim_comap s₀, dim_comap s] at this

end ArtinAllFields.EF.MC.ThinLocus
