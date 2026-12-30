import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.TorusPrime
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Basic
noncomputable section
namespace ArtinAllFields.BaseChange₃.Gen
open ArtinSoluble Iwasawa Fld Fld.Lev IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N m r m' r' : ℕ}
  {O R Ω Ω' Γ : Type} [CommRing O] [IsCoef p O] [CommRing R] [Field Ω] [CharP Ω p] [Field Ω'] [CharP Ω' p]
  [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] {Th : Theory E O}

theorem exists_point (𝔤 : Ideal R) [𝔤.IsPrime] (hp : (p : R) ∈ 𝔤) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : CharP Ω p) (_ : Infinite Ω) (y : R →+* Ω), RingHom.ker y = 𝔤 :=
  have := CutAux.charP_at hp
  ⟨AlgebraicClosure 𝔤.ResidueField, inferInstance, inferInstance, inferInstance,
    (algebraMap 𝔤.ResidueField _).comp (algebraMap R _), by ext; simp⟩

theorem generise [Infinite Ω'] {J : Ideal (Iwasawa R (S.Tor N))} {y : R →+* Ω} (h : Cuts (J.map (mapCoeff _ y)) m r) (z : R →+* Ω')
    (le : RingHom.ker z ≤ RingHom.ker y) : Cuts (J.map (mapCoeff _ z)) m r :=
  let ⟨_, hb, H⟩ := h.isOpen y
  H Ω' z fun e => hb (le e)

theorem taylor_triv {W : Type} [CommRing W] {x : Pt O Γ R} {y : R →+* W} {g : Γ} (h : x (of O g - 1) ∈ RingHom.ker y) :
    mapCoeff Γ y (x.taylor (of O g - 1)) = of W g - 1 := by
  have : y (x.chr g) = 1 := by simpa [Pt.coe_chr, sub_eq_zero] using h
  simp [Pt.taylor_of, this]

theorem of_emb_sub_one_mem_IU {a} (h : a ∈ S.U) (j : Fin N) : of O (S.emb j a) - 1 ∈ S.GlobalCharacterIdeal O j := of_sub_one_mem_augIdeal ⟨a, h, rfl⟩

theorem facts [IsLocalRing R] [IsNoetherianRing R] (P : Th.ComplexesTheorems) (hS : S.Large) {x : Pt O (S.Tor (N + 2)) R} (h : S.Near x)
    {a₀ a} (h₀ : S.IsChartUnit x.centre (Fin.last _) a₀) (ha : a ∈ S.U) {i} (hi : i < Fin.last _) (hz : S.zeta ∈ S.ratios x.centre i (Fin.last _)) :
    ∃ γ, x (S.u O _ a) - x (S.u O _ a₀) * γ ∈ Th.sheet x ∧ ∀ K, Th.sheet x ≤ K → x (S.u O _ a₀) ∈ K →
      (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ K ∧ Th.sheet (x.pull (S.trunc _)) ≤ K ∧
      (γ ∈ K → (S.eis O _).map x ≤ K → Sheet.rat x i (Fin.last _) S.zeta ∈ K ∧ Sheet.rat x i (Fin.last _) (S.zetaDifferential (S.kummerClass a)) ∈ K) := by
  have := Ideal.Quotient.nontrivial_iff.2 (P.sheet_ne_top hS h)
  have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Th.sheet x)) Ideal.Quotient.mk_surjective
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk (Th.sheet x)) Ideal.Quotient.mk_surjective
  have on := (P.on_map_iff hS h (h.map_finite (.of_surjective (Ideal.Quotient.mk (Th.sheet x)) Ideal.Quotient.mk_surjective))).2 Ideal.mk_ker.ge
  obtain ⟨γ, g1, g2⟩ := P.exists_gamma_zeta hS on (a := a₀) (by rwa [Pt.centre_map]) ha hi (by rwa [Pt.centre_map])
  obtain ⟨γ, rfl⟩ := Ideal.Quotient.mk_surjective γ
  rw [Sheet.map_pt] at g2
  have g2 : γ * Sheet.rat x i (Fin.last _) (S.zetaDifferential (S.kummerClass a₀)) - Sheet.rat x i (Fin.last _) (S.zetaDifferential (S.kummerClass a)) ∈ (S.eis O _).map x ⊔ Th.sheet x :=
    Ideal.mem_quotient_iff_mem_sup.1 g2
  refine ⟨γ, Ideal.Quotient.eq.1 g1, fun K hK ht => ?_⟩
  have I : (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ K := by
    have ex : ∀ j, ∃ b, S.IsChartUnit x.centre j b ∧ (j = Fin.last _ → b = a₀) := fun j => by
      by_cases e : j = Fin.last _
      · exact ⟨a₀, e ▸ h₀, fun _ => rfl⟩
      · exact (h.seed.exists_isT hS j).imp fun _ t => ⟨t.2, (absurd · e)⟩
    choose b b1 b2 using ex
    refine (P.globalCharacterIdeal_le_sup_span hS h (fun j => b1 j.succ) _).trans (sup_le hK (Ideal.span_le.2 ?_))
    rintro _ ⟨j, hj, rfl⟩
    beta_reduce
    rwa [Fin.last_le_iff.1 hj, b2 _ rfl, ← Sheet.apply_u]
  obtain ⟨θ, hθ⟩ := (P.atLevel hS N).exists_katz _ h.trunc.seed
  refine ⟨I, (le_sup_left.trans le_sup_left).trans ((P.sheet_sup_globalCharacterIdeal hS h hθ le_rfl).ge.trans (sup_le hK I)), fun hγ he => ⟨?_, ?_⟩⟩
  · exact (Sheet.map_linkIdeal_le.1 ((Ideal.map_mono le_sup_right).trans ((P.sheet_sup_sums hS h).ge.trans
      (sup_le hK ((Ideal.map_mono (iSup_le IU_le_eis_ideal)).trans he)))) _ _ hi hz).1
  · exact (Submodule.sub_mem_iff_right _ (K.mul_mem_right _ hγ)).1 (sup_le he hK g2)

theorem fibre {K : Ideal (Iwasawa Ω (S.Tor (N + 1)))} {I : Ideal (Iwasawa Ω S.LevelClassGroup)} {B : Set S.H} (hU : S.HasSplitArtinAndInjectiveUnits) {i} (hi : i < Fin.last N)
    (c : Cuts (tors Ω S.LevelClassGroup ⊔ augIdeal Ω (S.art '' B) ⊔ I) m r) (k1 : ∀ t, of Ω (S.trunc N t) - 1 ∈ K)
    (k2 : ∀ a ∈ S.U, of Ω (S.emb (Fin.last _) a) - 1 ∈ K) (k3 : ∀ a ∈ B, of Ω (S.emb (Fin.last _) a) - 1 ∈ K)
    (k4 : ∀ t, IsOfFinOrder t → of Ω t - 1 ∈ K) (k5 : I ≤ K.comap (push Ω (S.glob i / S.glob (Fin.last _))).toRingHom) : Cuts K m r := by
  obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi.ne
  set φ := S.glob i.castSucc / S.glob (Fin.last _) with hφ
  have po : ∀ g, (push Ω φ).toRingHom (of Ω g - 1) = of Ω (φ g) - 1 := by simp
  have key : ∀ K', K ≤ K' → ∀ b, (push Ω φ).toRingHom (of Ω (S.art b) - 1) ∈ K' ↔ of Ω (S.emb (Fin.last _) b) - 1 ∈ K' := fun K' le b => by
    have := Sd.character_eq_one_iff_sub_one_mem.2 (le (k2 (S.sec (S.art b) / b) (by change S.art _ = 1; rw [map_div, hU.artin_section, div_self'])))
    rw [map_div, map_div, div_eq_one] at this
    rw [po, ← Sd.character_eq_one_iff_sub_one_mem, ← Sd.character_eq_one_iff_sub_one_mem, hφ, Sd.glob_div, map_div, this, ← trunc_emb, Sd.character_eq_one_iff_sub_one_mem.2 (le (k1 _)), one_div, inv_eq_one]
  have : IsLocalHom (push Ω φ).toRingHom := ⟨by simp [Iwasawa.isUnit_iff]⟩
  rw [← mul_one r]
  refine Cuts.fibre (m' := 0) (push Ω φ).toRingHom (Ideal.map_le_iff_le_comap.2 (sup_le (sup_le ?_ ?_) k5)) c (cuts_zero_one.2 ?_)
  · exact augIdeal_le.2 fun g hg => by rw [Ideal.mem_comap, po]; exact k4 _ (φ.toMonoidHom.isOfFinOrder hg)
  · exact augIdeal_le.2 (Set.forall_mem_image.2 fun b hb => (key K le_rfl b).2 (k3 b hb))
  conv_lhs => rw [Iwasawa.maximalIdeal_eq, adicIdeal, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq]
  refine augIdeal_le.2 fun t _ => ?_
  have : t = S.trunc N (Fin.init t) * S.emb (Fin.last _) (t (Fin.last _)) := funext fun j => by
    induction j using Fin.lastCases <;> simp [Sd.trunc_apply, Sd.emb_apply, Fin.init]
  rw [← Sd.character_eq_one_iff_sub_one_mem, this, map_mul, Sd.character_eq_one_iff_sub_one_mem.2 (Ideal.mem_sup_left (k1 _)), one_mul, Sd.character_eq_one_iff_sub_one_mem, ← key _ le_sup_left]
  exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (CutAux.of_sub_one_mem _))

theorem rat_taylor (x : Pt O (S.Tor N) R) (y : R →+* Ω) (i j μ) :
    mapCoeff _ y (Sheet.rat x.taylor i j μ) = (push Ω (S.glob i / S.glob j)).toRingHom ((Sheet.rat (x.map y) i j).taylor μ) := by
  rw [Sheet.rat, Sheet.rat, ← Pt.map_apply, ← Pt.padicIntPoint_map, ← Pt.map_pull, ← Pt.taylor_map, Pt.taylor_pull, Pt.padicIntPoint_map, Sheet.taylor_padicIntPoint, Pt.map_apply]

variable [CA.IsCNL R] [PComplete p R]

theorem centre_taylor (x : Pt O Γ R) : x.taylor.centre = x.centre := by
  ext; simp [Iwasawa.isUnit_iff]
theorem near_taylor {x : Pt O (S.Tor N) R} (h : S.IsSeedPt x.centre) : S.Near x.taylor := .of_complete (by rwa [centre_taylor])

def fib (Th : Theory E O) (x : Pt O (S.Tor N) R) (A : Set (S.Tor N)) : Ideal (Iwasawa R (S.Tor N)) := Th.sheet x.taylor ⊔ augIdeal R A
theorem map_fib {x : Pt O (S.Tor N) R} {A} (y : R →+* Ω) :
    (fib Th x A).map (mapCoeff _ y) = (Th.sheet x.taylor).map (mapCoeff _ y) ⊔ augIdeal Ω A := by
  rw [fib, Ideal.map_sup, CutAux.map_augIdeal]
theorem fib_le {x : Pt O (S.Tor N) R} {A K} {y : R →+* Ω} :
    (fib Th x A).map (mapCoeff _ y) ≤ K ↔ Th.sheet x.taylor ≤ K.comap (mapCoeff _ y) ∧ ∀ a ∈ A, of Ω a - 1 ∈ K := by
  rw [map_fib, sup_le_iff, Ideal.map_le_iff_le_comap, augIdeal_le]
theorem cuts_of_forall {A : Type} [CommRing A] {I : Ideal A} (h : ∀ K, I ≤ K → Cuts K m r) : Cuts I m r := h I le_rfl

theorem step [Infinite Ω] [Infinite Ω'] (P : Th.ComplexesTheorems) (hS : S.Large) {x : Pt O (S.Tor (N + 2)) R} (h : S.IsSeedPt x.centre)
    {a₀ a} (h₀ : S.IsChartUnit x.centre (Fin.last _) a₀) (ha : a ∈ S.U) {i} (hi : i < Fin.last _) (hz : S.zeta ∈ S.ratios x.centre i (Fin.last _))
    {A B} (c : CutsLink S (S.ratios x.centre i (Fin.last _)) a B m' r') (hB : ∀ b ∈ B, S.emb (Fin.last (N + 1)) b ∈ (A : Set _)) (B₀ : a₀ ∈ B) (Ba : a ∈ B)
    (e : R →+* Ω') (y : R →+* Ω) (le : RingHom.ker y ≤ RingHom.ker e) (he : (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ RingHom.ker e)
    (hy : ¬ (S.GlobalCharacterIdeal O (Fin.last _)).map x ≤ RingHom.ker y) (ya : x (S.u O _ a) ∈ RingHom.ker y)
    (base : Cuts ((fib Th (x.pull (S.trunc _)) (S.trunc _ ⁻¹' A)).map (mapCoeff _ e)) m r) :
    Cuts ((fib Th x A).map (mapCoeff _ y)) (m + m') (r * r') := by
  have nx := near_taylor h
  obtain ⟨γ, hγ, H⟩ := facts P hS nx (a₀ := a₀) (by rwa [centre_taylor]) ha hi (by rwa [centre_taylor])
  obtain ⟨κ, _, _, _, z, kz⟩ := exists_point (maximalIdeal R) (PComplete.mem_maximalIdeal p R)
  have c1 : Cuts ((fib Th x A ⊔ Ideal.span {γ} ⊔ augIdeal R (Set.range (S.trunc _))).map (mapCoeff _ z)) m' r' := cuts_of_forall fun K hK => by
    rw [Ideal.map_sup, Ideal.map_sup, sup_le_iff, sup_le_iff, fib_le, CutAux.map_augIdeal, augIdeal_le, Set.forall_mem_range,
      Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem] at hK
    obtain ⟨⟨⟨ks, kA⟩, kγ⟩, kt⟩ := hK
    have T : ∀ {g}, of O g - 1 ∈ x.centre → (x.taylor (of O g - 1) ∈ K.comap (mapCoeff _ z) ↔ of κ g - 1 ∈ K) := fun hg => by
      rw [Ideal.mem_comap, taylor_triv (kz.ge hg)]
    have TU := fun j {a} (ha : a ∈ S.U) => T (h.eis_le (IU_le_eis_ideal j (of_emb_sub_one_mem_IU ha j)))
    obtain ⟨kU, -, kζ⟩ := H _ ks ((TU _ h₀.1).2 (kA _ (hB _ B₀)))
    have k2 := fun a ha => (TU _ (a := a) ha).1 (kU (Ideal.mem_map_of_mem _ (of_emb_sub_one_mem_IU ha _)))
    have kζ := kζ kγ (Ideal.map_le_iff_le_comap.2 (eis_le_iff.2 ⟨by
      rw [Ideal.mem_comap, Ideal.mem_comap, map_natCast, map_natCast, ← map_natCast (algebraMap κ _), CharP.cast_eq_zero, map_zero]
      exact zero_mem _, fun j a ha => (TU j ha).2 (by
      induction j using Fin.lastCases with
      | last => exact k2 a ha
      | cast j => rw [← trunc_emb]; exact kt _)⟩))
    rw [Ideal.mem_comap, Ideal.mem_comap, rat_taylor, rat_taylor] at kζ
    refine fibre (P.hypU hS) hi (c κ (Sheet.rat (x.map z) i (Fin.last _)) (by ext; rw [Sheet.mem_ratios, ← kz]; rfl)) kt k2
      (fun b hb => kA _ (hB b hb)) (fun t ht => ?_) (Ideal.span_le.2 (Set.pair_subset kζ.1 kζ.2))
    have : of O t - 1 ∈ tors O _ := of_sub_one_mem_augIdeal ht
    exact (T (Sheet.tors_le h this)).1 (ks (P.le_sheet hS nx (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ this))))
  have c2 := generise c1 e (kz ▸ le_maximalIdeal (RingHom.ker_ne_top e))
  rw [Ideal.map_sup, CutAux.map_augIdeal] at c2
  have c3 := CutAux.cuts_fibre_field (.id Ω') (S.trunc _) ?_ base c2
  · refine (generise c3 y le).of_le ?_
    rw [Ideal.map_sup, sup_le_iff, and_iff_right le_rfl, Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]
    obtain ⟨ks, kA⟩ := (fib_le (Th := Th) (x := x) (A := A) (y := y)).1 le_rfl
    generalize (fib Th x A).map (mapCoeff _ y) = K at ks kA ⊢
    have ka : x.taylor (S.u O _ a) ∈ K.comap (mapCoeff _ y) := by rw [Ideal.mem_comap, u, taylor_triv ya]; exact kA _ (hB _ Ba)
    rw [Ideal.map_le_iff_le_comap] at hy
    obtain ⟨μ, hμ, ne⟩ := SetLike.not_le_iff_exists.1 hy
    have := (H ((K.comap (mapCoeff _ y)).colon {γ}) (ks.trans Ideal.le_colon)
      (Submodule.mem_colon_singleton.2 ((Submodule.sub_mem_iff_right _ ka).1 (ks hγ)))).1 (Ideal.mem_map_of_mem _ hμ)
    rwa [Submodule.mem_colon_singleton, smul_eq_mul, Ideal.mem_comap, map_mul, Ideal.unit_mul_mem_iff_mem] at this
    rw [Iwasawa.isUnit_iff]; simpa using ne
  · obtain ⟨ks, kA⟩ := (fib_le (Th := Th) (x := x) (A := A) (y := e)).1 (Ideal.map_mono (le_sup_left (b := Ideal.span {γ})))
    generalize (fib Th x A ⊔ Ideal.span {γ}).map (mapCoeff _ e) = K at ks kA ⊢
    have := (H _ ks (by
      rw [Ideal.mem_comap, u, taylor_triv (he (Ideal.mem_map_of_mem _ (of_emb_sub_one_mem_IU h₀.1 _)))]; exact kA _ (hB _ B₀))).2.1
    have n2 := nx.trunc
    rw [Pt.taylor_pull] at this n2
    rw [(P.atLevel hS N).sheet_map _ _ (near_taylor (Near.of_complete h).trunc.seed) n2] at this
    rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap, fib_le]
    exact ⟨fun μ hμ => by simpa [push_mapCoeff] using this (Ideal.mem_map_of_mem _ hμ), fun t ht => by simpa using kA _ ht⟩

theorem sub_one_mem_of_pow {A : Type} [CommRing A] {I : Ideal A} (hI : I.IsRadical) (hp : (p : A) ∈ I) {a : A} {k : ℕ}
    (h : a ^ p ^ k - 1 ∈ I) : a - 1 ∈ I := by
  obtain ⟨w, hw⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (a - 1) 1 k
  rw [sub_add_cancel, one_pow] at hw
  refine hI ⟨p ^ k, ?_⟩
  convert sub_mem h (I.mul_mem_right ((a - 1) * w) hp) using 1
  rw [hw]; ring

theorem tors_le_of {A : Type} [CommRing A] {I : Ideal (Iwasawa A Γ)} (hI : I.IsRadical) (hp : (p : Iwasawa A Γ) ∈ I) : tors A Γ ≤ I :=
  augIdeal_le.2 fun g hg => by
    obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one (p := p) hg
    exact sub_one_mem_of_pow hI hp (k := k) (by rw [← map_pow, e, map_one, sub_self]; exact zero_mem _)
theorem tors_ker (z : Pt O (S.Tor N) Ω) : tors O _ ≤ RingHom.ker z :=
  tors_le_of (p := p) (RingHom.ker_isPrime z).isRadical (by simp)

theorem start [Infinite Ω] (P : Th.ComplexesTheorems) (hS : S.Large) {x : Pt O (S.Tor 1) R} (h : S.IsSeedPt x.centre) {A : Set (S.Tor 1)} {B}
    (c : CutsCl S B m r) (hB : ∀ b ∈ B, S.emb 0 b ∈ A) (y : R →+* Ω) (hy : (S.GlobalCharacterIdeal O 0).map x ≤ RingHom.ker y) :
    Cuts ((fib Th x A).map (mapCoeff _ y)) m r := cuts_of_forall fun K hK => by
  rw [fib_le, (P.one hS _ (near_taylor h)).2.1, Ideal.map_le_iff_le_comap, sup_le_iff] at hK
  obtain ⟨⟨kU, kt⟩, kA⟩ := hK
  set φ : S.LevelClassGroup →ₜ* S.Tor 1 := S.glob 0
  have po : ∀ g, (push Ω φ).toRingHom (of Ω g - 1) = of Ω (φ g) - 1 := by simp
  have key : ∀ K', K ≤ K' → ∀ b, (push Ω φ).toRingHom (of Ω (S.art b) - 1) ∈ K' ↔ of Ω (S.emb 0 b) - 1 ∈ K' := fun K' le b => by
    have u := of_emb_sub_one_mem_IU (O := O) (a := S.sec (S.art b) / b) (by change S.art _ = 1; rw [map_div, (P.hypU hS).artin_section, div_self']) (0 : Fin 1)
    have := le (kU u)
    rw [taylor_triv (hy (Ideal.mem_map_of_mem _ u)), ← Sd.character_eq_one_iff_sub_one_mem, map_div, map_div, div_eq_one] at this
    rw [po, ← Sd.character_eq_one_iff_sub_one_mem, ← Sd.character_eq_one_iff_sub_one_mem, ← this]; rfl
  have : IsLocalHom (push Ω φ).toRingHom := ⟨by simp [Iwasawa.isUnit_iff]⟩
  rw [← mul_one r]
  refine Cuts.fibre (m' := 0) (push Ω φ).toRingHom (Ideal.map_le_iff_le_comap.2 (sup_le ?_ ?_)) (c Ω) (cuts_zero_one.2 ?_)
  · refine augIdeal_le.2 fun g hg => ?_
    have t : of O (φ g) - 1 ∈ tors O _ := of_sub_one_mem_augIdeal (φ.toMonoidHom.isOfFinOrder hg)
    rw [Ideal.mem_comap, po, ← taylor_triv (x := x) (y := y) (tors_ker (x.map y) t)]
    exact kt t
  · exact augIdeal_le.2 (Set.forall_mem_image.2 fun b hb => (key K le_rfl b).2 (kA _ (hB b hb)))
  conv_lhs => rw [Iwasawa.maximalIdeal_eq, adicIdeal, maximalIdeal_eq_bot, Ideal.map_bot, bot_sup_eq]
  refine augIdeal_le.2 fun t _ => ?_
  have : t = S.emb 0 (t 0) := funext fun j => by simp [Sd.emb_apply, Fin.eq_zero j]
  rw [this, ← key _ le_sup_left]
  exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (CutAux.of_sub_one_mem _))

theorem chain [Infinite Ω] (P : Th.ComplexesTheorems) (hS : S.Large) (x : Pt O (S.Tor (N + 1)) R) (h : S.IsSeedPt x.centre)
    (𝔤 : Fin (N + 1) → Ideal R) (pr : ∀ j, (𝔤 j).IsPrime ∧ (p : R) ∈ 𝔤 j) (mono : Antitone 𝔤) (g0 : (S.GlobalCharacterIdeal O 0).map x ≤ 𝔤 0)
    (gU : ∀ i j, i < j → (S.GlobalCharacterIdeal O j).map x ≤ 𝔤 i ∧ ¬ (S.GlobalCharacterIdeal O j).map x ≤ 𝔤 j)
    (A : Set (S.Tor (N + 1))) (B : Fin (N + 1) → Set S.H) (hB : ∀ j, ∀ b ∈ B j, S.emb j b ∈ A) (m r : Fin (N + 1) → ℕ)
    (c0 : CutsCl S (B 0) (m 0) (r 0))
    (c : ∀ i j, i < j → ∀ 𝔭, 𝔭 = S.ratios x.centre i j → S.zeta ∈ 𝔭 → (∃ a ∈ S.U, a ∈ B j ∧ S.zetaDifferential (S.kummerClass a) ∉ 𝔭) ∧
      ∃ a ∈ S.U, a ∈ B j ∧ (x.chr (S.emb j a) : R) - 1 ∈ 𝔤 j ∧ CutsLink S 𝔭 a (B j) (m j) (r j))
    (y : R →+* Ω) (hy : RingHom.ker y = 𝔤 (Fin.last _)) : Cuts ((fib Th x A).map (mapCoeff _ y)) (∑ j, m j) (∏ j, r j) := by
  induction N generalizing Ω with
  | zero => rw [Fin.sum_univ_one, Fin.prod_univ_one]; exact start P hS h c0 (hB 0) y (g0.trans hy.ge)
  | succ N ih =>
    have := (pr (Fin.last N).castSucc).1
    obtain ⟨κ, _, _, _, e, ke⟩ := exists_point _ (pr (Fin.last N).castSucc).2
    have base := ih (Ω := κ) (x.pull (S.trunc _)) (Near.of_complete h).trunc.seed (fun j => 𝔤 j.castSucc) (fun _ => pr _)
      (fun _ _ le => mono le) (by rwa [Sheet.map_globalCharacterIdeal_trunc]) (fun i j lt => by rw [Sheet.map_globalCharacterIdeal_trunc]; exact gU _ _ lt)
      (S.trunc _ ⁻¹' A) (fun j => B j.castSucc) (fun j b hb => by rw [Set.mem_preimage, trunc_emb]; exact hB _ b hb)
      (fun j => m j.castSucc) (fun j => r j.castSucc) c0 (fun i j lt => by
        rw [Pt.centre_pull, ratios_trunc]; simp only [Pt.chr_pull, trunc_emb]; exact c _ _ lt) e ke
    obtain ⟨i, hi, l, un⟩ := h.seed (Fin.last _) (Nat.succ_pos _)
    obtain ⟨⟨a₀, U₀, B₀, d⟩, a, Ua, Ba, ya, ca⟩ := c i _ hi _ rfl l.zeta_mem
    have g := gU _ _ (Fin.castSucc_lt_last (Fin.last N))
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    exact step P hS h ⟨U₀, fun k hk z => by rwa [un k hk z]⟩ Ua hi l.zeta_mem ca (hB _) B₀ Ba e y
      (by rw [hy, ke]; exact mono (Fin.le_last _)) (g.1.trans ke.ge) (by rw [hy]; exact g.2) (by rwa [Sheet.apply_u, hy]) base
end ArtinAllFields.BaseChange₃.Gen
