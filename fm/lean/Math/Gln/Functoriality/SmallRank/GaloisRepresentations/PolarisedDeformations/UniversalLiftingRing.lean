import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UnramifiedQuotient
import Gln.Functoriality.SmallRank.NumberFields.SUnits.Hermite
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Matrix.GeneralLinearGroup LocalLiftingRing LocalLiftingRing.A

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

structure LiftingRingData (E : Cf l) (n : ℕ) where
  H : Subgroup G
  Z : Set G
  ρb : Rep n (kl l)
  K : Fld
  Γ : Finset G
  S : CompleteNoetherianLocalAlgebra E
  M : Rep n S.R
  sub : ∀ γ ∈ Γ, γ ∈ H
  zs : ∀ g ∈ Z, g ∈ H
  ker : ∀ g ∈ H, g ∈ Gal K → ρb g = 1
  gen : ∀ (Q : Type) [Group Q] (f : G → Q), IsHom H f → Sm H f → (∀ g ∈ Z, f g = 1) →
    (∀ g ∈ H, g ∈ Gal K → ∃ a : ℕ, f g ^ l ^ a = 1) → ∀ g ∈ H, f g ∈ Subgroup.closure (f '' Γ)

namespace LiftingRingData
variable (D : LiftingRingData E n) {B C : Type} [CommRing B] [CommRing C]

structure Tr (φ : D.S.R →+* B) (τ : Rep n B) : Prop where
  hom : IsHom D.H τ
  sm : Sm D.H τ
  pw : ∀ g ∈ D.H, g ∈ Gal D.K → ∃ a : ℕ, τ g ^ l ^ a = 1
  val : ∀ γ ∈ D.Γ, map φ (D.M γ) = τ γ
  one : ∀ g ∈ D.Z, τ g = 1

theorem pair {φ : D.S.R →+* B} {τ : Rep n B} {φ' : D.S.R →+* C} {τ' : Rep n C} (h : D.Tr φ τ)
    (h' : D.Tr φ' τ') : ∀ g ∈ D.H, ∃ m, map φ m = τ g ∧ map φ' m = τ' g := by
  intro g hg
  have h1 := D.gen _ (fun g => (τ g, τ' g)) (fun a ha b hb => by
    simp [h.hom a ha b hb, h'.hom a ha b hb]) (by
      obtain ⟨N, fd, hN⟩ := h.sm
      obtain ⟨N', fd', hN'⟩ := h'.sm
      exact ⟨N ⊔ N', inferInstance, fun g hg hg' => Prod.ext (hN g hg (Gal_anti le_sup_left hg'))
        (hN' g hg (Gal_anti le_sup_right hg'))⟩) (fun g hg => Prod.ext (h.one g hg) (h'.one g hg))
      (fun g hg hg' => by
      obtain ⟨a, ha⟩ := h.pw g hg hg'
      obtain ⟨b, hb⟩ := h'.pw g hg hg'
      refine ⟨a + b, Prod.ext ?_ ?_⟩
      · simp [pow_add, pow_mul, ha]
      · simp [add_comm a, pow_add, pow_mul, hb]) g hg
  have h2 : Subgroup.closure ((fun g => (τ g, τ' g)) '' D.Γ) ≤ ((map φ).prod (map φ')).range := by
    rw [Subgroup.closure_le]
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨D.M γ, Prod.ext (h.val γ hγ) (h'.val γ hγ)⟩
  obtain ⟨m, hm⟩ := h2 h1
  exact ⟨m, congrArg Prod.fst hm, congrArg Prod.snd hm⟩

structure Gd (J : Ideal D.S.R) (t : Rep n D.S.R) : Prop where
  le : J ≤ maximalIdeal D.S.R
  hom : ∀ a ∈ D.H, ∀ b ∈ D.H, Cong J (t (a * b)) (t a * t b)
  sm : ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ D.H, g ∈ Gal N → Cong J (t g) 1
  red : ∀ g ∈ D.H, map (rr D.S) (t g) = D.ρb g
  val : ∀ γ ∈ D.Γ, Cong J (D.M γ) (t γ)
  z : ∀ g ∈ D.Z, Cong J (t g) 1

variable {D} {J J' : Ideal D.S.R} {t t' : Rep n D.S.R}
theorem Gd.mono (h : D.Gd J t) (e : J ≤ J') (e' : J' ≤ maximalIdeal D.S.R) : D.Gd J' t :=
  ⟨e', fun a ha b hb => (h.hom a ha b hb).mono e,
    h.sm.imp fun _ h => ⟨h.1, fun g hg hg' => (h.2 g hg hg').mono e⟩, h.red,
    fun γ hγ => (h.val γ hγ).mono e, fun g hg => (h.z g hg).mono e⟩
theorem Gd.congr (h : D.Gd J t) (e : ∀ g ∈ D.H, Cong J (t' g) (t g)) : D.Gd J t' :=
  ⟨h.le, fun a ha b hb => ((e _ (D.H.mul_mem ha hb)).trans (h.hom a ha b hb)).trans
    ((e a ha).mul (e b hb)).symm,
    h.sm.imp fun _ h => ⟨h.1, fun g hg hg' => (e g hg).trans (h.2 g hg hg')⟩,
    fun g hg => ((cong_iff _).1 ((e g hg).mono (ker_residueMap D.S ▸ h.le))).trans (h.red g hg),
    fun γ hγ => (h.val γ hγ).trans (e γ (D.sub γ hγ)).symm,
    fun g hg => (e g (D.zs g hg)).trans (h.z g hg)⟩
theorem Gd.tr (h : D.Gd J t) {N : ℕ} (hN : maximalIdeal D.S.R ^ N ≤ J) :
    D.Tr (Ideal.Quotient.mk J) (push (Ideal.Quotient.mk J) t) := by
  refine ⟨fun a ha b hb => (cong_mk.1 (h.hom a ha b hb)).trans (map_mul _ _ _),
    h.sm.imp fun _ h => ⟨h.1, fun g hg hg' => (cong_mk.1 (h.2 g hg hg')).trans (map_one _)⟩,
    fun g hg hg' => lpow' (l_mem D.S) ?_ _ (by rwa [Ideal.mk_ker]), fun γ hγ => cong_mk.1 (h.val γ hγ),
    fun g hg => (cong_mk.1 (h.z g hg)).trans (map_one _)⟩
  rw [← ker_residueMap, cong_iff, h.red g hg, D.ker g hg hg', map_one]
theorem Gd.pair (h : D.Gd J t) (h' : D.Gd J' t') {N N' : ℕ} (hN : maximalIdeal D.S.R ^ N ≤ J)
    (hN' : maximalIdeal D.S.R ^ N' ≤ J') : ∀ g ∈ D.H, ∃ m, Cong J m (t g) ∧ Cong J' m (t' g) :=
  fun g hg => (D.pair (h.tr hN) (h'.tr hN') g hg).imp fun _ h => ⟨cong_mk.2 h.1, cong_mk.2 h.2⟩
theorem Gd.inf (h : D.Gd J t) (h' : D.Gd J' t') {N N' : ℕ} (hN : maximalIdeal D.S.R ^ N ≤ J)
    (hN' : maximalIdeal D.S.R ^ N' ≤ J') : ∃ m, D.Gd (J ⊓ J') m := by
  choose! m h1 h2 using h.pair h' hN hN'
  have a := h.congr h1
  have b := h'.congr h2
  obtain ⟨K, fd, hK⟩ := a.sm
  obtain ⟨K', fd', hK'⟩ := b.sm
  exact ⟨m, inf_le_left.trans h.le, fun x hx y hy i j => ⟨a.hom x hx y hy i j, b.hom x hx y hy i j⟩,
    ⟨K ⊔ K', inferInstance, fun g hg hg' i j => ⟨hK g hg (Gal_anti le_sup_left hg') i j,
      hK' g hg (Gal_anti le_sup_right hg') i j⟩⟩, a.red, fun x hx i j => ⟨a.val x hx i j, b.val x hx i j⟩,
    fun x hx i j => ⟨a.z x hx i j, b.z x hx i j⟩⟩

theorem exists_gd_cong_of_lift₂ (A : CompleteNoetherianLocalAlgebra E) {σ : Rep n A.R} (h : IsLift E D.H D.ρb (maximalIdeal A.R) σ)
    (hZ : ∀ g ∈ D.Z, σ g = 1)
    (φ : D.S.R →ₐ[OE E] A.R) (hφ : ∀ γ ∈ D.Γ, map (φ : D.S.R →+* A.R) (D.M γ) = σ γ) (N : ℕ) :
    ∃ t, D.Gd ((maximalIdeal A.R ^ (N + 1)).comap φ) t ∧
      ∀ g ∈ D.H, Cong (maximalIdeal A.R ^ (N + 1)) (map (φ : D.S.R →+* A.R) (t g)) (σ g) := by
  let π := Ideal.Quotient.mk (maximalIdeal A.R ^ (N + 1))
  have hl := lift_push h (Ideal.Quotient.mkₐ (OE E) (maximalIdeal A.R ^ (N + 1))) Ideal.le_comap_map
  have hr : ∀ g ∈ D.H, map (rr A) (σ g) = D.ρb g := fun g hg => (red_iff A _ _).1 (h.red g hg)
  have h1 : D.Tr (π.comp φ) (push π σ) := ⟨hl.hom, sm_of_cont_of_pow_eq_bot (map_mk_pow _ _) hl.cont,
    fun g hg hg' => lpow' (l_mem A) (by
      rw [← ker_residueMap, cong_iff, hr g hg, D.ker g hg hg', map_one]) _ Ideal.mk_ker.ge,
    fun γ hγ => congrArg (map π) (hφ γ hγ), fun g hg => by simp [push, hZ g hg]⟩
  choose! t ht _ using D.pair h1 h1
  have e : (maximalIdeal A.R ^ (N + 1)).comap φ = RingHom.ker (π.comp φ) := by
    ext x; simp [π, Ideal.Quotient.eq_zero_iff_mem]
  have hle := Ideal.pow_le_self (I := maximalIdeal A.R) N.succ_ne_zero
  have h2 : ∀ g ∈ D.H, Cong _ (map (φ : D.S.R →+* A.R) (t g)) (σ g) := fun g hg => cong_mk.2 (ht g hg)
  refine ⟨t, ⟨fun x hx => ?_, fun a ha b hb => ?_, h1.sm.imp fun K hK => ⟨hK.1, fun g hg hg' => ?_⟩,
    fun g hg => ?_, fun γ hγ => ?_, fun g hg => ?_⟩, h2⟩
  · rw [← ker_residueMap, RingHom.mem_ker, ← residueMap_algHom₂ φ, ← RingHom.mem_ker, ker_residueMap]
    exact hle hx
  · rw [e, cong_iff, map_mul, ht a ha, ht b hb, ht _ (D.H.mul_mem ha hb), h1.hom a ha b hb]
  · rw [e, cong_iff, map_one, ht g hg, hK.2 g hg hg']
  · rw [← hr g hg, ← (cong_iff _).1 ((h2 g hg).mono (ker_residueMap A ▸ hle))]
    ext i j
    exact (residueMap_algHom₂ φ _).symm
  · rw [e, cong_iff, ht γ (D.sub γ hγ), h1.val γ hγ]
  · rw [e, cong_iff, map_one, ht g (D.zs g hg), h1.one g hg]

theorem tower (h0 : ∃ t, D.Gd (maximalIdeal D.S.R) t) : ∃ (I : Ideal D.S.R) (t : ℕ → Rep n D.S.R),
    (∀ N, D.Gd (I ⊔ maximalIdeal D.S.R ^ (N + 1)) (t N)) ∧
    ∀ N J t, maximalIdeal D.S.R ^ (N + 1) ≤ J → D.Gd J t → I ≤ J := by
  choose J hJ hm using fun N => least D.S N (fun J => ∃ t, D.Gd J t) h0
    fun J J' h h' ⟨t, ht⟩ ⟨t', ht'⟩ => ht.inf ht' h h'
  choose t ht using fun N => (hJ N).2
  have hp : ∀ N, maximalIdeal D.S.R ^ (N + 1) ≤ maximalIdeal D.S.R := fun N =>
    Ideal.pow_le_self N.succ_ne_zero
  have anti : Antitone J := antitone_nat_of_succ_le fun N => hm _ _
    ((Ideal.pow_le_pow_right (Nat.le_succ _)).trans (hJ N).1) ⟨_, ht N⟩
  have step : ∀ N (x : J N), ∃ y : J (N + 1), x.1 - y.1 ∈ maximalIdeal D.S.R ^ (N + 1) := by
    intro N x
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hm N (J (N + 1) ⊔ _) le_sup_right
      ⟨_, (ht (N + 1)).mono le_sup_left (sup_le (ht _).le (hp N))⟩ x.2)
    exact ⟨⟨y, hy⟩, by simpa [← e] using hz⟩
  choose nx hnx using step
  refine ⟨⨅ N, J N, t, fun N => ?_, fun N J' t' h h' => (iInf_le _ N).trans (hm N _ h ⟨_, h'⟩)⟩
  refine (ht N).mono (fun x hx => ?_) (sup_le ((iInf_le _ N).trans (ht N).le) (hp N))
  let s : ∀ k, J (N + k) := fun k => Nat.rec ⟨x, hx⟩ (fun k y => nx (N + k) y) k
  have hs : ∀ k, (s k).1 - (s (k + 1)).1 ∈ maximalIdeal D.S.R ^ (N + k + 1) := fun k => hnx _ _
  have := D.S.complete
  obtain ⟨y, hy⟩ := prec_ex (I := maximalIdeal D.S.R) (fun k => (s k).1)
    (cauchy_of fun k => Ideal.pow_le_pow_right (by omega) (hs k))
  have h1 : ∀ k, x - (s k).1 ∈ maximalIdeal D.S.R ^ (N + 1) := fun k => by
    induction k with
    | zero => exact (sub_self x).symm ▸ zero_mem _
    | succ k ih => simpa using add_mem ih (Ideal.pow_le_pow_right (by omega) (hs k))
  refine Submodule.mem_sup.2 ⟨y, (Submodule.mem_iInf _).2 fun k => ?_, x - y, ?_, by simp⟩
  · simpa using sub_mem (anti (by omega : k ≤ N + (k + 1)) (s (k + 1)).2) ((hJ k).1 (hy (k + 1)))
  · simpa using add_mem (h1 (N + 1)) (hy (N + 1))

end LiftingRingData
end PolarisedDeformation.df2
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement IsLocalRing Matrix.GeneralLinearGroup LocalLiftingRing LocalLiftingRing.A

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {n : ℕ}

def IsUnivZ (E : Cf l) (H : Subgroup G) (Z : Set G) (ρb : Rep n (kl l)) (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R) :
    Prop := (IsLift E H ρb (maximalIdeal R.R) ρ ∧ ∀ g ∈ Z, ρ g = 1) ∧ ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep n A.R),
  IsLift E H ρb (maximalIdeal A.R) σ → (∀ g ∈ Z, σ g = 1) →
    ∃! f : R.R →ₐ[OE E] A.R, ∀ g ∈ H, push (f : R.R →+* A.R) ρ g = σ g

theorem LiftingRingData.univ (D : LiftingRingData E n) (h0 : ∃ t, D.Gd (maximalIdeal D.S.R) t)
    (hu : ∀ (A : CompleteNoetherianLocalAlgebra E) (f f' : D.S.R →ₐ[OE E] A.R),
      (∀ γ ∈ D.Γ, map (f : D.S.R →+* A.R) (D.M γ) = map (f' : D.S.R →+* A.R) (D.M γ)) → f = f')
    (he : ∀ (A : CompleteNoetherianLocalAlgebra E) (σ : Rep n A.R), (∀ g ∈ D.H, map (rr A) (σ g) = D.ρb g) →
      ∃ f : D.S.R →ₐ[OE E] A.R, ∀ γ ∈ D.Γ, map (f : D.S.R →+* A.R) (D.M γ) = σ γ) :
    ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), IsUnivZ E D.H D.Z D.ρb R ρ := by
  obtain ⟨I, t, ht, hI⟩ := LiftingRingData.tower h0
  have hle : I ≤ maximalIdeal D.S.R := le_sup_left.trans (ht 0).le
  let R := quotientCompleteLocal D.S I hle
  let π : D.S.R →ₐ[OE E] R.R := Ideal.Quotient.mkₐ (OE E) I
  have key : ∀ N {u v : GL (Fin n) D.S.R}, Cong (I ⊔ maximalIdeal D.S.R ^ N) u v →
      Cong (maximalIdeal R.R ^ N) (map (π : D.S.R →+* R.R) u) (map (π : D.S.R →+* R.R) v) :=
    fun N u v h i j => by
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (h i j)
      rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_pow, ← quot_max D.S I hle,
        map_sub] at this
      exact this
  have hlim : ∀ g ∈ D.H, ∃ u, ∀ N, Cong (maximalIdeal R.R ^ (N + 1)) u
      (map (π : D.S.R →+* R.R) (t N g)) := fun g hg => GL_lim R _ fun N => by
    obtain ⟨m, h1, h2⟩ := (ht N).pair (ht (N + 1)) le_sup_right le_sup_right g hg
    exact key _ (h1.symm.trans (h2.mono (sup_le_sup_left (Ideal.pow_le_pow_right (Nat.le_succ _)) _)))
  choose! ρ hρ using hlim
  have hval : ∀ γ ∈ D.Γ, ρ γ = map (π : D.S.R →+* R.R) (D.M γ) := fun γ hγ => cong_haus R fun N =>
    (hρ γ (D.sub γ hγ) N).trans (key _ ((ht N).val γ hγ)).symm
  refine ⟨R, ρ, ⟨⟨fun a ha b hb => cong_haus R fun N => ?_, fun N => ?_, fun g hg => ?_⟩,
    fun g hg => cong_haus R fun N => ?_⟩, fun A σ hσ hσZ => ?_⟩
  · have := key _ ((ht N).hom a ha b hb)
    rw [map_mul] at this
    exact ((hρ _ (D.H.mul_mem ha hb) N).trans this).trans ((hρ a ha N).mul (hρ b hb N)).symm
  · obtain ⟨K, fd, hK⟩ := (ht N).sm
    refine ⟨Gal K, (isOpen_Gal K).mem_nhds (Gal K).one_mem, fun g hg hg' => ?_⟩
    have := key _ (hK g hg' hg)
    rw [map_one] at this
    exact ((hρ g hg' N).trans this).mono (Ideal.pow_le_pow_right N.le_succ)
  · rw [red_iff, ← (ht 0).red g hg, (cong_iff _).1 ((hρ g hg 0).mono (by simp [ker_residueMap]))]
    ext i j
    exact residueMap_algHom₂ π _
  · have := key _ ((ht N).z g hg)
    rw [map_one] at this
    exact (hρ g (D.zs g hg) N).trans this
  obtain ⟨φ, hφ⟩ := he A σ fun g hg => (red_iff A _ _).1 (hσ.red g hg)
  choose s hs hs' using LiftingRingData.exists_gd_cong_of_lift₂ A hσ hσZ φ hφ
  have hp : ∀ N, maximalIdeal D.S.R ^ (N + 1) ≤ (maximalIdeal A.R ^ (N + 1)).comap φ := fun N =>
    (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap φ) (fun _ => map_max φ) _).trans
      (Ideal.le_comap_pow φ _)
  have hI' := fun N => hI N _ _ (hp N) (hs N)
  let f : R.R →ₐ[OE E] A.R := Ideal.Quotient.liftₐ I φ fun a ha =>
    haus_eq (I := maximalIdeal A.R) fun N => by
      simpa using Ideal.pow_le_pow_right N.le_succ (Ideal.mem_comap.1 (hI' N ha))
  have hf : ∀ g ∈ D.H, push (f : R.R →+* A.R) ρ g = σ g := fun g hg => cong_haus A fun N => by
    obtain ⟨m, h1, h2⟩ := (ht N).pair (hs N) le_sup_right (hp N) g hg
    have h3 := (h1.mono (sup_le (hI' N) (hp N))).symm.trans h2
    refine (((hρ g hg N).map f).trans fun i j => ?_).trans (hs' N g hg)
    have := Ideal.mem_comap.1 (h3 i j)
    rw [map_sub] at this
    exact this
  refine ⟨f, hf, fun f' hf' => Ideal.Quotient.algHom_ext _ (hu A _ _ fun γ hγ => ?_)⟩
  have := (hf' γ (D.sub γ hγ)).trans (hf γ (D.sub γ hγ)).symm
  simp only [push, hval γ hγ] at this
  exact this

theorem univExZ (fd : FiniteDimensional ℚ_[l] E) (H : Subgroup G) (Z : Set G)
    (hZ : ∀ g ∈ Z, g ∈ H) (ρb : Rep n (kl l)) (ov : Over E H ρb) (hρZ : ∀ g ∈ Z, ρb g = 1)
    (hG : ∀ N : Fld, FiniteDimensional ℚ N → ∃ Γ : Finset G, (∀ γ ∈ Γ, γ ∈ H) ∧
      ∀ (Q : Type) [Group Q] (f : G → Q), IsHom H f → Sm H f → (∀ g ∈ Z, f g = 1) →
      (∀ g ∈ H, g ∈ Gal N → ∃ a : ℕ, f g ^ l ^ a = 1) → ∀ g ∈ H, f g ∈ Subgroup.closure (f '' Γ)) :
    ∃ (R : CompleteNoetherianLocalAlgebra E) (ρ : Rep n R.R), IsUnivZ E H Z ρb R ρ := by
  obtain ⟨h1, ⟨K, fK, hK⟩, h3⟩ := ov
  obtain ⟨Γ, hΓ, hgen⟩ := hG K fK
  obtain ⟨S, x, hx, hS⟩ := ps_UP fd (Γ × Fin n × Fin n)
  choose! o ho using h3
  choose! t₀ ht₀ using fun g (hg : g ∈ H) => GL_lift S (Matrix.of fun i j => algebraMap _ _ (o g i j))
    (ρb g) fun i j => (residueMap_algebraMap₃ S _).trans (ho g hg i j)
  have hr : ∀ (γ : Γ) i j, rr S (algebraMap _ _ (o γ i j) + x (γ, i, j)) = (ρb γ).val i j :=
    fun γ i j => ((residueMap_eq_iff_sub_mem_maximalIdeal S).2 (by simpa using hx _)).trans (ho γ (hΓ γ γ.2) i j)
  choose! M hM using fun γ (hγ : γ ∈ Γ) => GL_lift S
    (Matrix.of fun i j => algebraMap _ _ (o γ i j) + x (⟨γ, hγ⟩, i, j)) (ρb γ) (hr ⟨γ, hγ⟩)
  have e₀ : ∀ g ∈ H, map (rr S) (t₀ g) = ρb g := fun g hg => by
    ext i j
    exact (congrArg (fun m => rr S (m i j)) (ht₀ g hg)).trans ((residueMap_algebraMap₃ S _).trans (ho g hg i j))
  have eM : ∀ (A : CompleteNoetherianLocalAlgebra E) (f : S.R →ₐ[OE E] A.R) (γ : Γ) i j, (map (f : S.R →+* A.R) (M γ)).val i j =
      algebraMap _ _ (o γ i j) + f (x (γ, i, j)) := fun A f γ i j =>
    (congrArg (fun m => f (m i j)) (hM γ γ.2)).trans (by simp)
  refine LiftingRingData.univ ⟨H, Z, ρb, K, Γ, S, M, hΓ, hZ, hK, hgen⟩ ⟨t₀, le_rfl, fun a ha b hb => ?_,
    ⟨K, fK, fun g hg hg' => ?_⟩, e₀, fun γ hγ => ?_, fun g hg => ?_⟩ (fun A f f' h => (hS A).1 _ _ ?_)
    fun A σ hσ => ?_
  · rw [← ker_residueMap, cong_iff, map_mul, e₀ a ha, e₀ b hb, e₀ _ (H.mul_mem ha hb), h1 a ha b hb]
  · rw [← ker_residueMap, cong_iff, map_one, e₀ g hg, hK g hg hg']
  · rw [← ker_residueMap, cong_iff, e₀ γ (hΓ γ hγ)]
    ext i j
    exact (congrArg (fun m => rr S (m i j)) (hM γ hγ)).trans (hr ⟨γ, hγ⟩ i j)
  · rw [← ker_residueMap, cong_iff, map_one, e₀ g (hZ g hg), hρZ g hg]
  · rintro ⟨γ, i, j⟩
    have := eM A f γ i j
    rw [h γ γ.2, eM A f' γ i j] at this
    exact (add_left_cancel this).symm
  · obtain ⟨f, hf⟩ := (hS A).2 (fun p => (σ p.1).val p.2.1 p.2.2 - algebraMap _ _ (o p.1 p.2.1 p.2.2))
      fun p => (residueMap_eq_iff_sub_mem_maximalIdeal A).1 ((congrArg (fun u : GL _ _ => u.val p.2.1 p.2.2)
        (hσ _ (hΓ _ p.1.2))).trans (ho _ (hΓ _ p.1.2) _ _).symm)
    refine ⟨f, fun γ hγ => ?_⟩
    ext i j
    rw [eM A f ⟨γ, hγ⟩, hf]
    simp

end PolarisedDeformation.df2
end
section

open scoped NumberField Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PolarisedDeformation.df2

lemma galCut {k N : Fld} (fd : FiniteDimensional ℚ N) {A : Type} [Group A] [Finite A] {σ : G → A}
    (h : IsHom (Gal k) σ) (hN : ∀ g ∈ Gal N, g ∈ Gal k ∧ σ g = 1) :
    ∃ Ω : Fld, FiniteDimensional ℚ Ω ∧ k ≤ Ω ∧ k.relfinrank Ω ≤ Nat.card A ∧
      ∀ g ∈ Gal k, g ∈ Gal Ω ↔ σ g = 1 := by
  let ξ : Gal k →* A := MonoidHom.mk' (fun g => σ g) fun a b => h a a.2 b b.2
  let H : Subgroup G := ξ.ker.map (Gal k).subtype
  have hH : IsOpen (H : Set G) := Subgroup.isOpen_mono (H₁ := Gal N)
    (fun g hg => ⟨⟨g, (hN g hg).1⟩, (hN g hg).2, rfl⟩) (isOpen_Gal N)
  let k' : Fld := IntermediateField.fixedField H
  have e : Gal k' = H := InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen hH⟩
  have hm : ∀ g : Gal k, (g : G) ∈ Gal k' ↔ ξ g = 1 := fun g => by
    rw [e]; simp [H]
  have hs : (Gal k').subgroupOf (Gal k) = ξ.ker := by
    ext g; exact hm g
  have hle : k ≤ k' := fun x hx => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨g, -, rfl⟩; exact mem_Gal.1 g.2 x hx
  have fd' : FiniteDimensional ℚ k' :=
    (InfiniteGalois.isOpen_iff_finite k').1 (by change IsOpen (Gal k' : Set G); rwa [e])
  refine ⟨k', fd', hle, ?_, fun g hg => hm ⟨g, hg⟩⟩
  rw [(relfinrank_eq hle).1, Subgroup.relIndex, hs, Subgroup.index_ker]
  exact Nat.card_le_card_of_injective _ Subtype.val_injective

lemma hermU {l : ℕ} (hl : 0 < l) (L' : Fld) (fL : FiniteDimensional ℚ L') (B : Finset ℕ) :
    ∃ N₁ : Fld, FiniteDimensional ℚ N₁ ∧ ∀ (V : Subgroup (Gal L')), V.Normal → ∀ s : Gal L',
      s ^ l ∈ V → (∀ g, ∃ i : ℕ, ∃ u ∈ V, g = s ^ i * u) → ∀ N' : Fld, FiniteDimensional ℚ N' →
      (∀ g : Gal L', (g : G) ∈ Gal N' → g ∈ V) →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g : Gal L', (g : G) ∈ Ine P → g ∈ V) →
      ∀ g : Gal L', (g : G) ∈ Gal N₁ → g ∈ V := by
  obtain ⟨N₁, f₁, h₁⟩ := WeilDeligneTheory.hermite L' B l fL
  refine ⟨N₁, f₁, fun V hV s hsl hgen N' fN' hN' hram g hg1 => ?_⟩
  classical
  let σ : G → Gal L' ⧸ V := fun g => if h : g ∈ Gal L' then QuotientGroup.mk ⟨g, h⟩ else 1
  have hσ : ∀ g : Gal L', σ g = QuotientGroup.mk g := fun g => by simp [σ]
  have hσ1 : ∀ g : Gal L', σ g = 1 ↔ g ∈ V := fun g => by rw [hσ, QuotientGroup.eq_one_iff]
  have hom : IsHom (Gal L') σ := fun a ha b hb => by
    rw [hσ ⟨a * b, mul_mem ha hb⟩, hσ ⟨a, ha⟩, hσ ⟨b, hb⟩]; rfl
  let F : Fin l → Gal L' ⧸ V := fun i => QuotientGroup.mk (s ^ (i : ℕ))
  have hF : Function.Surjective F := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i, u, hu, rfl⟩ := hgen g
    refine ⟨⟨i % l, Nat.mod_lt _ hl⟩, QuotientGroup.eq.2 ?_⟩
    have : s ^ i = s ^ (i % l) * (s ^ l) ^ (i / l) := by
      rw [← pow_mul, ← pow_add, Nat.mod_add_div]
    rw [this, mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
    exact mul_mem (pow_mem hsl _) hu
  have : Finite (Gal L' ⧸ V) := Finite.of_surjective F hF
  have hc : Nat.card (Gal L' ⧸ V) ≤ l := by
    simpa using Nat.card_le_card_of_surjective F hF
  obtain ⟨Ω, fΩ, hle, hrk, hiff⟩ := galCut (fd_sup fL fN') hom fun g hg =>
    ⟨Gal_sup_le_left hg, (hσ1 ⟨g, Gal_sup_le_left hg⟩).2 (hN' _ (Gal_sup_le_right hg))⟩
  have hΩ := h₁ Ω fΩ hle (hrk.trans hc) fun P hP hB x hx =>
    (hiff x hx.2).2 ((hσ1 ⟨x, hx.2⟩).2 (hram P hP hB ⟨x, hx.2⟩ hx.1))
  exact (hσ1 g).1 ((hiff g g.2).1 (Gal_anti hΩ hg1))

theorem mazur_condition_of_trivial_on_inertia {l : ℕ} (hl : l.Prime) (L : Fld) (fL : FiniteDimensional ℚ L) (B : Finset ℕ) (N : Fld)
    (hN : FiniteDimensional ℚ N) : ∃ Γ : Finset G, (∀ γ ∈ Γ, γ ∈ Gal L) ∧
      ∀ (Q : Type) [Group Q] (f : G → Q), IsHom (Gal L) f → Sm (Gal L) f →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal L, f g = 1) →
      (∀ g ∈ Gal L, g ∈ Gal N → ∃ a : ℕ, f g ^ l ^ a = 1) →
      ∀ g ∈ Gal L, f g ∈ Subgroup.closure (f '' Γ) := by
  have fL' : FiniteDimensional ℚ ↥(L ⊔ N : Fld) := fd_sup fL hN
  have le : Gal (L ⊔ N) ≤ Gal L := Gal_sup_le_left
  have l2 : Gal (L ⊔ N) ≤ Gal N := Gal_sup_le_right
  obtain ⟨N₁, f₁, h₁⟩ := hermU hl.pos (L ⊔ N) fL' B
  obtain ⟨Γ, g1, g2⟩ := LocalLiftingRing.B.coset_reps (Gal L) ((L ⊔ N) ⊔ N₁) (fd_sup fL' f₁)
  refine ⟨Γ, g1, fun Q _ f hf ⟨N₂, f₂, h₂⟩ hram hp => ?_⟩
  have dec : ∀ g ∈ Gal L, ∃ γ ∈ Γ, ∃ u ∈ Gal (L ⊔ N), u ∈ Gal N₁ ∧ g = γ * u := fun g hg => by
    obtain ⟨γ, a, b⟩ := g2 g hg
    exact ⟨γ, a, _, Gal_sup_le_left b, Gal_sup_le_right b, by group⟩
  suffices H : ∀ u ∈ Gal (L ⊔ N), f u ∈ Subgroup.closure (f '' Γ) by
    intro g hg
    obtain ⟨γ, a, u, b, -, rfl⟩ := dec g hg
    rw [hf _ (g1 γ a) _ (le b)]
    exact mul_mem (Subgroup.subset_closure ⟨γ, a, rfl⟩) (H u b)
  obtain ⟨φ, hφ⟩ : ∃ φ : Gal (L ⊔ N) →* Q, ∀ g, φ g = f g :=
    ⟨MonoidHom.mk' (fun g => f g) fun a b => hf _ (le a.2) _ (le b.2), fun _ => rfl⟩
  have : Finite φ.range := by
    obtain ⟨Γ₂, a, b⟩ := LocalLiftingRing.B.coset_reps (Gal (L ⊔ N)) N₂ f₂
    refine Set.Finite.to_subtype (s := (φ.range : Set Q)) ((Γ₂.finite_toSet.image f).subset ?_)
    rintro _ ⟨g, rfl⟩
    obtain ⟨γ, c, d⟩ := b g g.2
    have m := le (mul_mem (inv_mem (a γ c)) g.2)
    refine ⟨γ, c, ?_⟩
    have := hf _ (le (a γ c)) _ m
    rw [h₂ _ m d] at this
    simpa [hφ] using this.symm
  have pg : IsPGroup l φ.range := by
    rintro ⟨_, g, rfl⟩
    exact (hp g (le g.2) (l2 g.2)).imp fun a e => Subtype.ext (by simpa [hφ] using e)
  by_contra! c
  obtain ⟨V, s, m2, m3, m4, m5, m1⟩ := LocalLiftingRing.B.burnside_exists_normal_subgroup_prime_cyclic_quotient hl φ pg (Subgroup.closure (f '' Γ)) (by
    obtain ⟨u, a, b⟩ := c
    exact ⟨⟨u, a⟩, by rwa [hφ]⟩)
  have key := h₁ V m3 s m4 m5 N₂ f₂
    (fun g hg => m1 g (by rw [hφ, h₂ g (le g.2) hg]; exact one_mem _))
    (fun P hP hB g hg => m1 g (by rw [hφ, hram P hP hB g ⟨hg, le g.2⟩]; exact one_mem _))
  refine m2 (eq_top_iff.2 fun x _ => ?_)
  obtain ⟨g, hg⟩ := x
  obtain ⟨γ, a, u, b, d, rfl⟩ := dec g (le hg)
  have hγ : γ ∈ Gal (L ⊔ N) := (mul_mem_cancel_right b).1 hg
  have : (⟨γ * u, hg⟩ : Gal (L ⊔ N)) = ⟨γ, hγ⟩ * ⟨u, b⟩ := rfl
  rw [this]
  exact V.mul_mem (m1 _ (by rw [hφ]; exact Subgroup.subset_closure ⟨γ, a, rfl⟩)) (key ⟨u, b⟩ d)

end PolarisedDeformation.df2
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.df1

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

theorem pv {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep a A) (g : G) :
    (push f ρ g).val = f.mapMatrix (ρ g).val := rfl

theorem tr_push {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (ρ : Rep a A) (g : G) :
    (push f ρ g).val.trace = f (ρ g).val.trace := by
  simp [pv, Matrix.trace, map_sum]

def Gens (F L : Fld) {q : ℕ} (Q : TaylorWilesData₂ E q) {R : Type} [CommRing R] [Algebra (OE E) R] (ρ : Rep a R)
    (e : Fin q → Matrix (Fin a) (Fin a) R) (pp qq : Fin q → Fin a) (cc : Fin q → R) : Set R :=
  {x | (∃ s ∈ Gal F, s ∉ Gal L ∧ ∃ g ∈ Gal L, x = algebraMap (OE E) R (integralCyclotomicChar E g) ^ (a - 1) *
      (ρ (s * g * s⁻¹)).val.trace - (ρ g⁻¹).val.trace) ∨
    (∃ i, ∃ g ∈ loc L (Q.P i), ∃ j k, x = (e i * (ρ g).val - (ρ g).val * e i) j k) ∨
    (∃ i, ∃ τ ∈ Ine (Q.P i) ⊓ Gal L, ∃ j k, x = (((ρ τ).val - 1) * (1 - e i)) j k) ∨
    (∃ i, ∃ τ ∈ Ine (Q.P i) ⊓ Gal L, ∃ j k,
      x = (e i * (ρ τ).val * e i - (((ρ τ).val * e i) (pp i) (qq i) * cc i) • e i) j k)}

theorem eq_one_sub_add_smul_of_idempotent {R : Type} [CommRing R] {X e : Matrix (Fin a) (Fin a) R} {ψ : R} (he : e * e = e)
    (h1 : (X - 1) * (1 - e) = 0) (h2 : e * X = X * e) (h3 : e * X * e = ψ • e) :
    X = 1 - e + ψ • e := by
  have a1 : X * (1 - e) = 1 - e := by
    rw [← sub_eq_zero, ← h1]; noncomm_ring
  have a2 : X * e = ψ • e := by rw [← h3, h2, mul_assoc, he]
  calc X = X * (1 - e) + X * e := by rw [mul_sub, mul_one, sub_add_cancel]
    _ = 1 - e + ψ • e := by rw [a1, a2]

theorem mat_eq_of {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {M : Matrix (Fin a) (Fin a) A}
    (h : ∀ j k, f (M j k) = 0) : M.map f = 0 := by
  ext j k; exact h j k

theorem mapMatrix_algebraMap_eq {A B : Type} [CommRing A] [CommRing B] [Algebra (OE E) A] [Algebra (OE E) B]
    (f : A →ₐ[OE E] B) (α : OE E) : (f : A →+* B).mapMatrix (algebraMap (OE E) (Matrix (Fin a) (Fin a) A) α) =
      algebraMap (OE E) (Matrix (Fin a) (Fin a) B) α := by
  ext i j; by_cases h : i = j <;> simp [Matrix.algebraMap_matrix_apply, h]

theorem mapMatrix_smul_eq {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (c : A)
    (M : Matrix (Fin a) (Fin a) A) : f.mapMatrix (c • M) = f c • f.mapMatrix M := by ext; simp

theorem MI_maximalIdeal_mapMatrix {R A : CompleteNoetherianLocalAlgebra E} (f : R.R →ₐ[OE E] A.R) {M : Matrix (Fin a) (Fin a) R.R}
    (h : EntriesMemIdeal₂ (maximalIdeal R.R) M) : EntriesMemIdeal₂ (maximalIdeal A.R) ((f : R.R →+* A.R).mapMatrix M) :=
  fun i j => map_max f (h i j)

theorem idem_X {R : Type} [CommRing R] {e : Matrix (Fin a) (Fin a) R} (he : e * e = e) (ψ : R) :
    (1 - e + ψ • e) * e = ψ • e ∧ e * (1 - e + ψ • e) * e = ψ • e ∧ (1 - e + ψ • e - 1) * (1 - e) = 0 := by
  have h1 : (1 - e + ψ • e) * e = ψ • e := by simp [add_mul, sub_mul, he]
  refine ⟨h1, by rw [mul_assoc, h1, mul_smul_comm, he], ?_⟩
  rw [show (1 : Matrix (Fin a) (Fin a) R) - e + ψ • e - 1 = ψ • e - e by abel, sub_mul, smul_mul_assoc,
    mul_sub, mul_one, he, sub_self, smul_zero, sub_zero]

structure TaylorWilesRelationData (F L : Fld) (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) {q : ℕ} (Q : TaylorWilesData₂ E q) (R : CompleteNoetherianLocalAlgebra E)
    (ρ : Rep a R.R) (e : Fin q → Matrix (Fin a) (Fin a) R.R) (pp qq : Fin q → Fin a) (cc : Fin q → R.R) :
    Prop where
  lift : IsLift E (Gal L) ρb (maximalIdeal R.R) ρ
  unr : UnrOut F L T Q.P ρ
  idem : ∀ i, e i * e i = e i
  comm : ∀ i, Commute (ρ (Q.φ i)).val (e i)
  red : ∀ i, EntriesMemIdeal₂ (maximalIdeal R.R) (((ρ (Q.φ i)).val - algebraMap (OE E) _ (Q.α i)) * e i)
  unit : ∀ i, IsUnit (((ρ (Q.φ i)).val - algebraMap (OE E) _ (Q.α i)) * (1 - e i) + e i)
  cc : ∀ i, cc i * e i (pp i) (qq i) = 1
  phi : ∀ i, Q.φ i ∈ loc L (Q.P i)

variable {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q : ℕ} {Q : TaylorWilesData₂ E q} {R : CompleteNoetherianLocalAlgebra E}
  {ρ : Rep a R.R} {e : Fin q → Matrix (Fin a) (Fin a) R.R} {pp qq : Fin q → Fin a} {cc : Fin q → R.R}

theorem TaylorWilesRelationData.gl_of (D : TaylorWilesRelationData F L T ρb Q R ρ e pp qq cc) (A : CompleteNoetherianLocalAlgebra E) (f : R.R →ₐ[OE E] A.R)
    (hx : ∀ x ∈ Gens F L Q ρ e pp qq cc, f x = 0) : PolarisedTaylorWilesLift F L T ρb Q A (push (f : R.R →+* A.R) ρ) := by
  set φ : R.R →+* A.R := (f : R.R →+* A.R)
  have hz : ∀ M : Matrix (Fin a) (Fin a) R.R, (∀ j k, f (M j k) = 0) → φ.mapMatrix M = 0 :=
    fun M h => by ext j k; exact h j k
  refine ⟨lift_push D.lift f fun r hr => map_max f hr, fun s hs hsL g hg => ?_,
    fun P hP hO hS g hg => ?_, fun i => ?_⟩
  · have := hx _ (Or.inl ⟨s, hs, hsL, g, hg, rfl⟩)
    rw [map_sub, map_mul, map_pow, AlgHom.commutes, sub_eq_zero] at this
    rw [tr_push, tr_push]; exact this
  · simp only [push, D.unr P hP hO hS g hg, map_one]
  · have hloc : ∀ τ ∈ Ine (Q.P i) ⊓ Gal L, τ ∈ loc L (Q.P i) := fun τ hτ => ⟨Ine_le_Dec _ hτ.1, hτ.2⟩
    have hc : ∀ g ∈ loc L (Q.P i), (push φ ρ g).val * φ.mapMatrix (e i) =
        φ.mapMatrix (e i) * (push φ ρ g).val := fun g hg => by
      have h0 := hz _ fun j k => hx _ (Or.inr (Or.inl ⟨i, g, hg, j, k, rfl⟩))
      rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
      rw [pv]; exact h0.symm
    have hM : (push φ ρ (Q.φ i)).val - algebraMap (OE E) _ (Q.α i) =
        φ.mapMatrix ((ρ (Q.φ i)).val - algebraMap (OE E) _ (Q.α i)) := by rw [map_sub, mapMatrix_algebraMap_eq, pv]
    refine ⟨φ.mapMatrix (e i), fun τ => f ((((ρ τ).val * e i) (pp i) (qq i)) * cc i),
      ⟨by rw [← map_mul, D.idem i], hc, fun τ hτ => ?_, ?_, ?_⟩⟩
    · refine eq_one_sub_add_smul_of_idempotent (by rw [← map_mul, D.idem i]) ?_ (hc τ (hloc τ hτ)).symm ?_
      · have h0 := hz _ fun j k => hx _ (Or.inr (Or.inr (Or.inl ⟨i, τ, hτ, j, k, rfl⟩)))
        rwa [map_mul, map_sub, map_sub, map_one, ← pv] at h0
      · have h0 := hz _ fun j k => hx _ (Or.inr (Or.inr (Or.inr ⟨i, τ, hτ, j, k, rfl⟩)))
        rwa [map_sub, mapMatrix_smul_eq, map_mul, map_mul, ← pv, sub_eq_zero] at h0
    · rw [hM, ← map_mul]; exact MI_maximalIdeal_mapMatrix f (D.red i)
    · rw [hM, ← map_one φ.mapMatrix, ← map_sub, ← map_mul, ← map_add]; exact (D.unit i).map _

theorem TaylorWilesRelationData.e_eq (D : TaylorWilesRelationData F L T ρb Q R ρ e pp qq cc) (A : CompleteNoetherianLocalAlgebra E) (f : R.R →ₐ[OE E] A.R) (i : Fin q)
    {e' : Matrix (Fin a) (Fin a) A.R} {ψ : G → A.R}
    (hw : IsTaylorWilesCondition L (Q.P i) (Q.φ i) (Q.α i) A (push (f : R.R →+* A.R) ρ) e' ψ) :
    e' = (f : R.R →+* A.R).mapMatrix (e i) := by
  set φ : R.R →+* A.R := (f : R.R →+* A.R)
  have hM : (push φ ρ (Q.φ i)).val - algebraMap (OE E) _ (Q.α i) =
      φ.mapMatrix ((ρ (Q.φ i)).val - algebraMap (OE E) _ (Q.α i)) := by rw [map_sub, mapMatrix_algebraMap_eq, pv]
  refine uniq_e A hw.idem (by rw [← map_mul, D.idem i])
    (Commute.sub_left (hw.comm _ (D.phi i)) (Algebra.commutes _ _)) ?_ hw.red ?_ hw.unit ?_
  · rw [hM]; exact (((D.comm i).sub_left (Algebra.commutes _ _))).map φ.mapMatrix
  · rw [hM, ← map_mul]; exact MI_maximalIdeal_mapMatrix f (D.red i)
  · rw [hM, ← map_one φ.mapMatrix, ← map_sub, ← map_mul, ← map_add]; exact (D.unit i).map _

theorem TaylorWilesRelationData.gens_of (D : TaylorWilesRelationData F L T ρb Q R ρ e pp qq cc) (A : CompleteNoetherianLocalAlgebra E) (f : R.R →ₐ[OE E] A.R)
    (h : PolarisedTaylorWilesLift F L T ρb Q A (push (f : R.R →+* A.R) ρ)) : ∀ x ∈ Gens F L Q ρ e pp qq cc, f x = 0 := by
  set φ : R.R →+* A.R := (f : R.R →+* A.R)
  have hz : ∀ M : Matrix (Fin a) (Fin a) R.R, φ.mapMatrix M = 0 → ∀ j k, f (M j k) = 0 :=
    fun M h j k => congrFun (congrFun h j) k
  intro x hx
  rcases hx with ⟨s, hs, hsL, g, hg, rfl⟩ | ⟨i, g, hg, j, k, rfl⟩ | ⟨i, τ, hτ, j, k, rfl⟩ |
    ⟨i, τ, hτ, j, k, rfl⟩
  · have := h.pol s hs hsL g hg
    rw [tr_push, tr_push] at this
    rw [map_sub, map_mul, map_pow, AlgHom.commutes]; exact sub_eq_zero.2 this
  · obtain ⟨e', ψ, hw⟩ := h.tw i
    have he := D.e_eq A f i hw
    refine hz _ ?_ j k
    rw [map_sub, map_mul, map_mul, ← pv, ← he, hw.comm g hg, sub_self]
  · obtain ⟨e', ψ, hw⟩ := h.tw i
    have he := D.e_eq A f i hw
    refine hz _ ?_ j k
    rw [map_mul, map_sub, map_sub, map_one, ← pv, ← he, hw.ine τ hτ]
    exact (idem_X hw.idem _).2.2
  · obtain ⟨e', ψ, hw⟩ := h.tw i
    have he := D.e_eq A f i hw
    have hX := idem_X hw.idem (ψ τ)
    refine hz _ ?_ j k
    have h1 : φ ((((ρ τ).val * e i) (pp i) (qq i)) * cc i) = ψ τ := by
      have h2 : φ (((ρ τ).val * e i) (pp i) (qq i)) = ((push φ ρ τ).val * e') (pp i) (qq i) := by
        rw [pv, he, ← map_mul]; rfl
      rw [map_mul, h2, hw.ine τ hτ, hX.1, Matrix.smul_apply, he, smul_eq_mul, mul_assoc]
      have h3 : φ.mapMatrix (e i) (pp i) (qq i) * φ (cc i) = 1 := by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, ← map_mul, mul_comm, D.cc i, map_one]
      rw [h3, mul_one]
    rw [map_sub, mapMatrix_smul_eq, map_mul, map_mul, ← pv, ← he, h1, hw.ine τ hτ, hX.2.1, sub_self]

end PolarisedDeformation.df2
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing PolarisedDeformation.df1

namespace PolarisedDeformation.df2
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {a : ℕ}

theorem not_same {F : Fld} {P P' : Ideal Zb} {p : ℕ} (hp : (p : Zb) ∈ P') (hP : (p : Zb) ∉ P) :
    ¬ Same F P' P := by
  rintro ⟨g, -, rfl⟩
  apply hP
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem,
    show g⁻¹ • (p : Zb) = p from map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) p]
  exact hp

open Classical in
noncomputable def prU (P : Ideal Zb) : ℕ :=
  if h : P.IsMaximal then (@exists_prime_under P h).choose else 0

theorem prU_prime_and_mem {P : Ideal Zb} (h : P.IsMaximal) : (prU P).Prime ∧ (prU P : Zb) ∈ P := by
  rw [prU, dif_pos h]; exact (@exists_prime_under P h).choose_spec

theorem exists_finset_off_imp_out_and_not_same (F : Fld) (T : Finset (Ideal Zb)) (hT : ∀ P ∈ T, P.IsMaximal) {q : ℕ}
    (QP : Fin q → Ideal Zb) (hQ : ∀ i, (QP i).IsMaximal) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, Off B P → GreenbergWilesCohomology.Out F T P ∧ ∀ i, ¬ Same F (QP i) P := by
  classical
  refine ⟨T.image prU ∪ Finset.univ.image (fun i => prU (QP i)), fun P hB =>
    ⟨fun P' hP' => ?_, fun i => ?_⟩⟩
  · have := prU_prime_and_mem (hT P' hP')
    exact not_same this.2 (hB _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hP')) this.1)
  · have := prU_prime_and_mem (hQ i)
    exact not_same this.2
      (hB _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) this.1)

theorem glift_congr (hW : D.TWb) {F L : Fld} {T : Finset (Ideal Zb)} {ρb : Rep a (kl l)} {q N : ℕ}
    {Q : TaylorWilesData₂ E q} (hR : Res F L T E ρb) (hQ : Q.Ok F L T ρb N) {A : CompleteNoetherianLocalAlgebra E} {r r' : Rep a A.R}
    (h : PolarisedTaylorWilesLift F L T ρb Q A r) (e : ∀ g ∈ Gal L, r g = r' g) : PolarisedTaylorWilesLift F L T ρb Q A r' :=
  ((hW l a E F L T ρb q N Q A r hR hQ).1 h).2.1 A (AlgHom.id _ _) 1 r' (fun i j => by simp)
    (fun g hg => by simp [cj, push, e g hg])

theorem rr_trace₂ (A : CompleteNoetherianLocalAlgebra E) (M : Matrix (Fin a) (Fin a) A.R) :
    rr A M.trace = ((rr A).mapMatrix M).trace := by simp [Matrix.trace, map_sum]

end PolarisedDeformation.df2
end
