import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Defect
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Levels.WideLevels
noncomputable section
namespace ArtinSoluble.C.Mix.ValuationRingPoints
open Iwasawa System Expansion Lines MatRep

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K : LimitField p} {S T U : Set (Place p)} {w z : Place p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {fr : Frame t K}
  {R R' σ : Type} [CommRing R] [CommRing R'] [Fintype σ] [DecidableEq σ] {Q : σ → Marked p}

variable (W K S) in
abbrev univ : MatRep K.toSubgroup Unit (Iwasawa W (Cl K.toSubgroup S)) := ofChar (universalChar W K.toSubgroup S)

theorem univ_apply (g) : univ K S W g () () = of W (toCl _ S g) := by simp

theorem cobd_eq (ρ : MatRep K.toSubgroup Unit R) (g) : cobd ρ.lin 1 g () = ρ g () () - 1 := by simp [cobd, Matrix.mulVec, dotProduct]

theorem map_val {G : Type} (f : R →+* R') (c : G →₀ R) (y) : f (Gal.val c y) = Gal.val (c.mapRange f f.map_zero) fun g => f (y g) := by
  simp [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index, map_finsuppSum]

theorem val_congr {G : Type} {c : G →₀ R} {y y'} (h : ∀ g ∈ c.support, y g = y' g) : Gal.val c y = Gal.val c y' :=
  Finset.sum_congr rfl fun g hg => congrArg (c g * ·) (h g hg)

theorem rebase {A : Type} [CommRing A] [CA.IsCNL A] [Algebra A R] [IsLocalRing R] {ρ : MatRep K.toSubgroup Unit R} {Δ Δ' : (σ → 𝔾 p) → R}
    (hU : IsStable K U) (hz : z ∈ U) (hw : w ∈ U) (h : Gal.IsGal A ρ T U z Δ) (h' : Gal.IsGal A ρ T U w Δ') :
    ∃ u : Rˣ, ∀ {R' : Type} [CommRing R'] (f : R →+* R') (c : σ → _), (∀ i, Gal.val (c i) (fun g => f (ρ (inK _ g) () ()) - 1) = 0) →
      Gal.app (f ∘ Δ') c = f u * Gal.app (f ∘ Δ) c := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  obtain ⟨e, rfl⟩ := Gal.IsDet.unique ⟨n, inferInstance, inferInstance, D, u, P, fun _ => rfl⟩ h'
  have b := (P _).mapsTo (RowCoker.rel D)
  obtain ⟨M, hM⟩ := DetForm.exists_eq_mul (B := D) (A := .of fun g : K.toSubgroup => u (w, g • w) () - u (z, g • z) () - (ρ g () () - 1) • u (z, w) ())
    (funext fun g => by
      have := congrFun ((b.add z hz w hw (g • w) (hU g g.2 w hw)).trans (b.add z hz (g • z) (hU g g.2 z hz) (g • w) (hU g g.2 w hw)).symm) ()
      have e := congrFun (b.equiv g z w) ()
      simp only [Pi.add_apply, e] at this
      change ∑ j, _ • RowCoker.gen D j = 0
      simp [mvec, Finset.smul_sum, sub_smul, mul_smul, Finset.sum_sub_distrib] at this ⊢
      linear_combination (norm := abel) this)
  refine ⟨e, fun f c hc => ?_⟩
  have k : ∀ (x) (g : σ → 𝔾 p), f (Matrix.fromRows D (.of fun i => u (x, inK K.toSubgroup (g i) • x) ())).det =
      (Matrix.fromRows (D.map f) (.of fun i => (fun g j => f (u (x, inK K.toSubgroup g • x) () j)) (g i))).det := fun x g =>
    (f.map_det _).trans (congrArg _ (by ext (_ | _) <;> rfl))
  simp only [Function.comp_def, map_mul, h, Gal.app_mul]
  rw [Gal.app_det (fun g j => f (u (w, inK K.toSubgroup g • w) () j)) (k w), Gal.app_det (fun g j => f (u (z, inK K.toSubgroup g • z) () j)) (k z)]
  refine congrArg _ (Eq.trans ?_ (DetForm.det_add_mul _ _ (.of fun i k => Gal.val (c i) fun g => f (M (inK _ g) k))))
  congr 2
  ext i j
  refine (sub_eq_self.mpr (mul_eq_zero_of_left (hc i) (f (u (z, w) () j)))).symm.trans ?_
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := congrArg f (congrFun₂ hM (inK _ g) j)
  simp [Matrix.mul_apply, mul_assoc, ← Finset.mul_sum] at this ⊢
  linear_combination c i g * this

def part {ι : Type} (Δ : (ι ⊕ σ → 𝔾 p) → R) (Q : σ → Marked p) (J : Finset σ) (g : ι → 𝔾 p) : R :=
  Δ (Sum.elim g fun w => if w ∈ J then (Q w).φ else (Q w).τ)

theorem num_eq {ι : Type} [Fintype ι] [DecidableEq ι] (Δ : (ι ⊕ σ → 𝔾 p) → R) (c J) : Gal.num Δ c Q J = Gal.app (part Δ Q J) c := by
  rw [Gal.num, ← Gal.app_app]
  exact congrArg (Gal.app · c) (funext fun g => Eq.trans (congrArg _ (by ext (_ | _) : 1 <;> rfl)) (Gal.app_single _))

variable (W S) in
abbrev dv (l : Dir p (Cl K.toSubgroup T)) (g : 𝔾 p) : Iwasawa W (Cl K.toSubgroup S) := algebraMap W _ (algebraMap ℤ_[p] W (l (toCl _ T (inK _ g))).toAdd)

set_option maxHeartbeats 600000 in
theorem expansion (hp : p ≠ 2) (ht : t.Good) (hK : t.Over K) (hS : IsLevel K S) (hT : IsLevel K T) (k : S ⊆ T) (kQ : primes K Q ⊆ T) (new : IsNew K S Q)
    (test : ∀ i, toCl K.toSubgroup S (inK _ (Q i).φ) = 1) (hz : z ∈ etale t S) {Δ : fr.Form T W} (hΔ : fr.IsXi Δ) :
    ∃ (Δ₀ : (Fin fr.n ⊕ σ → 𝔾 p) → Iwasawa W (Cl K.toSubgroup S)) (u : _), Gal.IsGal (Iwasawa W (Cl K.toSubgroup S)) (univ K S W) (S ∪ primes K Q) (etale t S) z Δ₀ ∧
      ∀ {R : Type} [CommRing R] (f : Iwasawa W (Cl K.toSubgroup S) →+* R),
        ((∀ w ∈ T \ (S ∪ primes K Q), ∀ φ : K.toSubgroup, w.IsFrob K φ → IsUnit (f (1 - of W (toCl _ S φ)))) → IsUnit (f u)) ∧
        ∀ l ∈ DirectionsTrivialOn K T (pPlaces p), ∀ c : fr.Vec R, (∀ i, Gal.IsCycle ((univ K S W).map f) (fr.place i).D (c i)) →
          Gal.app (f ∘ taylor k l (Fintype.card σ) Δ) c =
            f u * form (Gal.num (f ∘ Δ₀) c Q) (fun i => f (dv S W l (Q i).τ)) fun i => -f (dv S W l (Q i).φ) := by
  have := zpFinite hS
  have := zpFinite hT
  have := local_push (W := W) (Cl.map (le_refl K.toSubgroup) k)
  have hQ : IsPrimeSet K (primes K Q) := isPrimeSet_iUnion _
  have dj : ∀ w ∈ S, w ∉ primes K Q := fun w h e => by
    obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.mp e
    exact new.not_mem i ((hS.stable.smul_mem_iff hg).mp h)
  have cS : above p t.conn ⊆ S := conn_subset.trans hS.pPlaces_subset
  have τ1 : ∀ i, toCl K.toSubgroup S (inK _ (Q i).τ) = 1 := fun i => by
    rw [inK_of_mem (new.deep i).isTau.1.2, ← cl_coe]; exact cl_tau (new.deep i) (new.not_mem i)
  have rS := (isRep_universalChar (W := W) hS).mono (Set.subset_union_left (t := primes K Q))
  obtain ⟨Δ₀, -, h₀⟩ := Gal.exists_plucker hp (fr.defect ht hK hS hz) rS new
  replace h₀ : Gal.IsGal _ (univ K S W) _ _ z Δ₀ := h₀ _ (.id _ _) (by simp [test, τ1])
  have eT : T \ primes K Q ∪ primes K Q = T := Set.diff_union_of_subset kQ
  have hT' : IsLevel K (T \ primes K Q) := ⟨hT.1.diff hQ.stable, fun w h => ⟨hT.2 h, dj w (hS.2 h)⟩⟩
  obtain ⟨Δ₁, h₁, h₂⟩ := Gal.exists_plucker (A := Iwasawa W (Cl K.toSubgroup T)) (ρ := univ K T W) (Q := Q) hp (fr.defect ht hK hT' ⟨⟨k hz.1, dj z hz.1⟩, hz.2⟩)
    (by rw [eT]; exact isRep_universalChar W hT) ⟨new.deep, fun i h => h.2 (Set.mem_iUnion.mpr ⟨i, Place.mem_prime_self _ _⟩), new.inj⟩
  rw [eT] at h₁ h₂
  replace h₂ : Gal.IsGal (Iwasawa W (Cl K.toSubgroup S)) (univ K S W) T (etale t S ∪ T \ (S ∪ primes K Q)) z (lower K.toSubgroup W k ∘ Δ₁) := by
    let _ := (lower K.toSubgroup W k).toRingHom.toAlgebra
    have := (h₂ (Iwasawa W (Cl K.toSubgroup S)) ⟨(lower K.toSubgroup W k).toRingHom, fun _ => rfl⟩ (by simp [test, τ1])).map hT.1 (primeSet_etale ht hK hT').stable
      ((isRep_universalChar W hT).map _) (.id _) (lower K.toSubgroup W k).toRingHom fun _ => rfl
    convert this using 1
    · exact MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp
    · ext w; have := @k w; have := @cS w; have := dj w
      simp only [Set.mem_union, Set.mem_diff]; grind
    · rfl
  rw [show etale t (T \ primes K Q) ∪ primes K Q = etale t T by
    ext w; have := @kQ w; have := @cS w; have := dj w
    simp only [Set.mem_union, Set.mem_diff]; grind] at h₁
  obtain ⟨m, v, hv⟩ := (hT.1.diff (hS.union hQ).stable).exists_reps
  choose φ hφ using fun i => (v i).exists_isFrob K
  obtain ⟨u₁, e₁⟩ := (h₀.level (hS.union hQ).stable hT.stable (primeSet_etale ht hK hS).stable (fun _ h => .inl h.1) (Set.union_subset k kQ) hz rS hv
    (φ := fun i => ⟨_, (hφ i).mem⟩) hφ).unique h₂
  replace h₁ : Gal.IsGal (Iwasawa W (Cl K.toSubgroup T)) (univ K T W) T (etale t T) z fun g => lineForm Q (part Δ₁ Q · g) := by
    simp only [Gal.app_line, num_eq, Gal.app_single, univ_apply] at h₁; exact h₁
  obtain ⟨z', hz', hΔ⟩ := hΔ
  obtain ⟨u₂, e₂⟩ := rebase (primeSet_etale ht hK hT).stable ⟨k hz.1, hz.2⟩ hz' h₁ hΔ
  refine ⟨Δ₀, lower K.toSubgroup W k u₂ * (u₁ * ∏ i, (1 - univ K S W ⟨_, (hφ i).mem⟩ () ())), h₀, fun {R} _ f => ⟨fun h => ?_, fun l hl c hc => ?_⟩⟩
  · rw [map_mul, map_mul, map_prod]
    exact ((u₂.isUnit.map _).map f).mul ((u₁.isUnit.map f).mul (IsUnit.prod_univ_iff.mpr fun i => by rw [univ_apply]; exact h _ (hv.mem i) _ (hφ i)))
  let F := (PowerSeries.map f).comp (ser (lower K.toSubgroup W k) l)
  have co : ∀ (Δ : (Fin fr.n → 𝔾 p) → PowerSeries R) (n : ℕ), (Gal.app Δ fun i => (c i).mapRange PowerSeries.C (map_zero _)).coeff n = Gal.app (fun g => (Δ g).coeff n) c :=
    fun Δ n => by
      rw [Gal.app_eq_sum _ _ fun i => Finsupp.support_mapRange]
      simp only [Finsupp.mapRange_apply, ← map_prod, map_sum, PowerSeries.coeff_C_mul]; rfl
  have := congrArg (PowerSeries.coeff (Fintype.card σ)) (e₂ F (fun i => (c i).mapRange PowerSeries.C (map_zero _)) fun i => by
    have z := congrArg PowerSeries.C (hc i).zero
    rw [Gal.evalChainOnCocycle, map_val, map_zero] at z
    rw [← z]
    refine val_congr fun g hg => ?_
    have m := (hc i).mem g (Finsupp.support_mapRange hg)
    rw [cobd_eq]
    simp [F, hl (fr.place i) (by simpa [Frame.place, pPlaces] using B.place_mem 1) (inK _ g) (by rw [inK_of_mem m.2]; exact m.1)])
  rw [← Gal.app_mul, co, co] at this
  refine this.trans ?_
  simp only [form, num_eq, Gal.app, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  obtain ⟨r, r1, r2⟩ := lead_lineForm (Q := Q) hT (lower K.toSubgroup W k) (by simp [τ1]) (by simp [test]) (part Δ₁ Q · g) l
  rw [Function.comp_apply, ← map_mul, RingHom.comp_apply, PowerSeries.coeff_map, map_mul, r1, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_pos le_rfl,
    Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, r2, constantCoeff_ser, form, Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [part, show lower K.toSubgroup W k (Δ₁ _) = _ from congrFun e₁ _]
  simp only [part, Expansion.mono, map_mul, map_prod, map_neg, Function.comp_apply, dv]; ring

variable (K S U Q) in
structure Takes {R : Type} [NormedCommRing R] (h : K.toSubgroup → R) (x y : σ → R) : Prop where
  hom : C.Lev.IsHom (U ∪ primes K Q) h
  triv : ∀ w ∈ S, ∀ g : K.toSubgroup, ↑g ∈ w.D → h g = 0
  τ : ∀ i, h (inK _ (Q i).τ) = x i
  φ : ∀ i, h (inK _ (Q i).φ) = y i

theorem exists_takes {R : Type} [NormedCommRing R] (j : ℤ_[p] →+* R) (hj : Continuous j) (hS : IsLevel K S) (new : IsNew K S Q)
    (o : Aux.Onto K R (S ∪ primes K Q) U) (x y : σ → R) : ∃ h, Takes K S U Q h x y := by
  choose f fτ fφ _ using fun i => (new.deep i).exists_coords
  obtain ⟨F, h1, h2, h3⟩ := o.exists_char (fun i => (Q i).w) mem_add new.inj fun i =>
    (Aux.mulHom (.mk' (fun t : ℤ_[p] × ℤ_[p] => x i * j t.1 + y i * j t.2) fun _ _ => by simp; ring) (by simp only [AddMonoidHom.mk'_apply]; fun_prop)).comp (f i)
  replace h1 : ∀ i (g : K.toSubgroup) (h : ↑g ∈ (Q i).w.D), (F g).toAdd = x i * j (f i ⟨g, h, g.2⟩).toAdd.1 + y i * j (f i ⟨g, h, g.2⟩).toAdd.2 := h1
  refine ⟨fun g => (F g).toAdd, { cont := F.continuous, mul := map_mul F, unr := fun w h => h3 w (h <| .inl ·) fun i e => h (.inr (Set.mem_iUnion.mpr ⟨i, e⟩)) },
    fun w h => h2 w (.inl h) fun i ⟨g, hg, e⟩ => new.not_mem i ((hS.stable.smul_mem_iff hg).mp (e ▸ h)), fun i => ?_, fun i => ?_⟩
  · rw [inK_of_mem (new.deep i).isTau.1.2, h1 i _ (Place.I_le_D _ (new.deep i).isTau.1.1), fτ i _ rfl]; simp
  · rw [inK_of_mem (new.deep i).isFrob.mem, h1 i _ (new.deep i).isFrob.mem_D, fφ i _ rfl]; simp

theorem exists_takes_rat (hS : IsLevel K S) (new : IsNew K S Q) (o : Aux.Onto K ℚ_[p] (S ∪ primes K Q) U) (x y : σ → ℤ_[p]) :
    ∃ N : ℕ, N ≠ 0 ∧ ∃ h, Takes K S U Q h (fun i => N * x i) fun i => N * y i := by
  obtain ⟨h, H⟩ := exists_takes PadicInt.Coe.ringHom continuous_subtype_val hS new o (x ·) (y ·)
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn H.hom.cont.continuousOn
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt b (show (1 : ℝ) < p from mod_cast (Fact.out : p.Prime).one_lt)
  obtain ⟨k, hk⟩ : ∃ k : K.toSubgroup → ℤ_[p], ∀ g, k g = p ^ n * h g := ⟨fun g => ⟨p ^ n * h g, by
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow]; exact inv_mul_le_one_of_le₀ ((hb g trivial).trans hn.le) (by positivity)⟩, fun _ => rfl⟩
  exact ⟨p ^ n, NeZero.ne _, k, {
      cont := continuous_induced_rng.mpr ((H.hom.cont.const_mul _).congr fun g => (hk g).symm)
      mul := fun a b => PadicInt.ext (by simp [hk, H.hom.mul, mul_add])
      unr := fun w a g b => PadicInt.ext (by simp [hk, H.hom.unr w a g b]) },
    fun w a g b => PadicInt.ext (by simp [hk, H.triv w a g b]), fun i => PadicInt.ext (by simp [hk, H.τ]), fun i => PadicInt.ext (by simp [hk, H.φ])⟩

theorem Takes.dir {h} {x y : σ → ℤ_[p]} (H : Takes K S U Q h x y) : ∃ l ∈ DirectionsTrivialOn K (S ∪ primes K Q ∪ U) S,
    ∀ i, l (toCl _ _ (inK _ (Q i).τ)) = .ofAdd (x i) ∧ l (toCl _ _ (inK _ (Q i).φ)) = .ofAdd (y i) :=
  let ⟨l, e⟩ := (H.hom.mono (T := S ∪ primes K Q ∪ U) fun _ h => h.symm.imp_left .inr).exists_dir
  ⟨l, fun w a g b => (e g).trans (H.triv w a g b), fun i => ⟨(e _).trans (H.τ i), (e _).trans (H.φ i)⟩⟩

theorem aux_frob {P : Cl K.toSubgroup S → Prop} (a : Aux.IsAux K (S ∪ primes K Q) (Subtype.val '' {g : K.toSubgroup | P (toCl _ S g)}) U) :
    ∀ w ∈ (S ∪ primes K Q ∪ U) \ (S ∪ primes K Q), ∀ φ : K.toSubgroup, w.IsFrob K φ → P (toCl _ S φ) := fun w h φ hφ => by
  obtain ⟨_, ⟨g, hg, rfl⟩, -, e⟩ := a.cl_frob (h.1.resolve_left h.2) hφ
  rwa [← cl_coe, e S Set.subset_union_left, cl_coe]

theorem test_of {n} {Q : Fin n → Marked p} (hS : IsLevel K S) (new : IsNew K S Q) (test : ∀ i, toCl K.toSubgroup S (inK _ (Q i).φ) = 1)
    {P : Cl K.toSubgroup S → Prop} (a : Aux.IsAux K (S ∪ primes K Q) (Subtype.val '' {g : K.toSubgroup | P (toCl _ S g)}) U) (deep : ∀ w ∈ U, w.IsDeep K)
    (l : Dir p (Cl K.toSubgroup S)) (hl : ∀ g, P g → l g ≠ 1) {h} {x y : _ → ℤ_[p]} (H : Takes K S U Q h x y) (e : ∀ i, x i = 0 ∧ y i ≠ 0) :
    Test K S (S ∪ primes K Q ∪ U) Q := by
  obtain ⟨m, hm⟩ := ((H.hom.drop new.deep fun i => (H.τ i).trans (e i).1).mono (T := (S ∪ primes K Q ∪ U) \ primes K Q)
    fun w h => ⟨.inr h, fun e => Set.disjoint_left.mp a.disjoint (.inr e) h⟩).exists_dir
  refine ⟨(hS.union (isPrimeSet_iUnion _)).union a.primeSet, Set.subset_union_left, new, test, fun w h => ⟨deep w (h.1.resolve_left h.2), ?_⟩,
    m, fun w a g b => (hm g).trans (H.triv w (hS.2 a) g b), fun i => by rw [hm, H.φ]; exact (e i).2⟩
  obtain ⟨φ, hφ⟩ := w.exists_isFrob K
  exact ⟨⟨φ, hφ.mem⟩, l, hφ, hl _ (aux_frob a w h _ hφ)⟩

end ArtinSoluble.C.Mix.ValuationRingPoints
