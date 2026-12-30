import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.EqualComponents.GeneralClosedPoints
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Form
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
open Ideal.Quotient (mkₐ mk_surjective eq_zero_iff_mem)
open Polynomial (aeval)
open MC.ThinLocus (ser_ext series_ext isLocalHom_of_padicInt exists_factor)
open scoped ArtinAllFields.EF.MC.ThinLocus
variable {p : ℕ} [Fact p.Prime] {O A B σ : Type} [CommRing O] [CommRing A] [CommRing B]

theorem factor_inj (i : B →+* O) (inj : Injective i) (φ : A →+* O) (h : ∀ a, ∃ b, i b = φ a) : ∃ ψ : A →+* B, ∀ a, i (ψ a) = φ a := by
  choose ψ e using h
  exact ⟨.mk' ⟨⟨ψ, inj (by simp [e])⟩, fun _ _ => inj (by simp [e])⟩ fun _ _ => inj (by simp [e]), e⟩

theorem content [IsCNL A] [IsLocalRing B] [IsNoetherianRing B] {m : A →+* B} [IsLocalHom m] (fl : m.Flat) (b : B) :
    ∃ c : Ideal A, ∀ J : Ideal A, b ∈ J.map m ↔ c ≤ J := by
  have ne := (map_maximalIdeal_lt_top m).ne
  algebraize [m]
  obtain ⟨c, h⟩ := VerticalConstants.exists_content (F := (⊥ : Submodule A B)) (fun J x k => by
    simp only [bot_sup_eq, ← Submodule.sup_smul] at k ⊢
    simp only [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_sup, Ideal.map_pow] at k ⊢
    refine eq_zero_iff_mem.1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := B ⧸ J.map (algebraMap A B)) _ ne).le ((Submodule.mem_iInf _).2 fun n => ?_))
    rw [Ideal.smul_top_eq_map]
    exact Ideal.mem_quotient_iff_mem_sup.2 (by rw [sup_comm]; exact k n)) b
  simp only [bot_sup_eq, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at h
  exact ⟨c, fun J => ⟨fun k => (h.2 (Common.mem_map_inf h.1 k) inf_le_left).trans inf_le_right, fun l => Ideal.map_mono l h.1⟩⟩

variable (O) in
def IntMod [Algebra O A] (I : Ideal A) (a : A) : Prop := ∃ F : Polynomial O, F.Monic ∧ aeval a F ∈ I

theorem intMod_comap [Algebra O A] [Algebra O B] (f : A →ₐ[O] B) {I : Ideal B} {a} : IntMod O (I.comap f) a ↔ IntMod O I (f a) := by
  simp only [IntMod, Polynomial.aeval_algHom_apply, Ideal.mem_comap]
theorem intMod_ker [Algebra O A] [Algebra O B] (f : A →ₐ[O] B) {a} : IntMod O (RingHom.ker f) a ↔ IsIntegral O (f a) := intMod_comap f
theorem IntMod.mono [Algebra O A] {I J : Ideal A} {a} (h : IntMod O I a) (l : I ≤ J) : IntMod O J a := h.imp fun _ k => ⟨k.1, l k.2⟩

variable (O) in
theorem exists_quot [Algebra O A] {P : Ideal A} (_ : P.IsPrime) (c : IsCNL (A ⧸ P)) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsCNL V) (_ : Algebra O V) (π : A →ₐ[O] V), Surjective π ∧ RingHom.ker π = P :=
  ⟨A ⧸ P, inferInstance, inferInstance, c, inferInstance, mkₐ O P, mk_surjective, Ideal.mk_ker⟩

section
variable [IsCNL O]

theorem max_le {Q : Ideal (Ser O σ)} (c : ∀ a ∈ maximalIdeal O, algebraMap O _ a ∈ Q) (x : ∀ i, Ser.X O i ∈ Q) : maximalIdeal _ ≤ Q := fun r m =>
  (Q.sub_mem_iff_left (c _ (Ser.mem_max_iff.1 m))).1 (Ideal.span_le.2 (Set.range_subset_iff.2 x) (Ser.sub_const_mem r))

theorem finite_of_le [IsCNL A] [Algebra O A] [IsLocalHom (algebraMap O A)] (r : VerticalConstants.Res O A)
    (h : ∀ Q : Ideal A, Q.IsPrime → maximalIdeal O ≤ Q.comap (algebraMap O A) → maximalIdeal A ≤ Q) : Module.Finite O A := by
  refine RingHom.finite_algebraMap.1 (finite_of_radical (maximalIdeal O) _ (le_antisymm ((Ideal.IsPrime.radical_le_iff inferInstance).2 (map_maximalIdeal_le _)) ?_) r.surj)
  rw [Ideal.radical_eq_sInf]
  exact le_sInf fun Q k => h Q k.2 (Ideal.map_le_iff_le_comap.1 k.1)

theorem finite_of_int [IsCNL A] [Algebra O A] {f : Ser O σ →ₐ[O] A} (s : Surjective f) (h : ∀ i, IsIntegral O (f (Ser.X O i))) : Module.Finite O A := by
  have := MC.ThinLocus.local_onto s
  have : IsLocalHom (algebraMap O A) := ⟨fun a h => (AnalyticLocalRing.loc (O := O) (B := Ser O σ)).1 a (.of_map f _ (by rwa [f.commutes]))⟩
  refine finite_of_le (VerticalConstants.res_ser.map f s) fun Q q l => s.forall.2 fun r m => max_le (Q := Q.comap f) (fun a k => by simpa using l k) (fun i => ?_) fun u => m (u.map f)
  exact by_contra fun n => (Ideal.comap_lt_comap_of_integral_mem_sdiff (le_maximalIdeal q.ne_top) ⟨MC.ThinLocus.Cut.X_mem f i, n⟩ (h i)).not_ge
    ((le_maximalIdeal Ideal.IsPrime.ne_top').trans l)

theorem local_ev [IsLocalRing B] [Algebra O B] [AnalyticLocalRing O B] {a : σ → B} (m : ∀ i, a i ∈ maximalIdeal B) : IsLocalHom (Ser.ev O a) :=
  (Ser.isLocalHom_iff _).2 fun i => by rw [Ser.ev_X m]; exact m i

theorem zero_of_infinite [IsDomain O] {f : Ser O Unit} (h : {x ∈ maximalIdeal O | Ser.ev O (fun _ => x) f = 0}.Infinite) : f = 0 := by
  have := MC.ThinLocus.Cut.isCompleteNoetherianLocal_series_of_finite₂ (O := O) (σ := Unit)
  have : IsLocalHom (algebraMap O O) := ⟨fun _ => id⟩
  refine (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top).le (Ideal.mem_iInf.2 fun n => ?_)
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
  obtain ⟨x, m, z⟩ := h.nonempty
  have := Ser.sub_mem (.id O _) ((Algebra.ofId O _).comp (Ser.ev O fun _ => x)) (I := .span {Ser.X O () - algebraMap O _ x})
    (fun _ => Ideal.subset_span (by simp [Ser.ev_X fun _ => m])) f
  rw [AlgHom.comp_apply, z, map_zero, sub_zero] at this
  obtain ⟨g, rfl : _ = f⟩ := Ideal.mem_span_singleton'.1 this
  rw [pow_succ]
  refine Ideal.mul_mem_mul (ih ((h.diff (Set.finite_singleton x)).mono ?_)) (sub_mem (Ser.X_mem _) fun u => m (AnalyticLocalRing.loc.1 _ u))
  rintro y ⟨⟨k, z⟩, (ne : y ≠ x)⟩
  exact ⟨k, by simpa [Ser.ev_X fun _ => k, sub_eq_zero, ne] using z⟩

theorem finite_line [IsCNL B] [IsDomain B] [Algebra O B] [IsLocalHom (algebraMap O B)] {a : σ → B} (m : ∀ i, a i ∈ maximalIdeal B) (d : σ → B) {r}
    (ne : Ser.ev O a r ≠ 0) : {x ∈ maximalIdeal B | Ser.ev O (fun i => a i + x * d i) r = 0}.Finite := by
  have := MC.ThinLocus.Cut.isCompleteNoetherianLocal_series_of_finite₂ (O := B) (σ := Unit)
  have : IsLocalHom (algebraMap B B) := ⟨fun _ => id⟩
  have := AnalyticLocalRing.loc (O := B) (B := Ser B Unit)
  let := ((algebraMap B (Ser B Unit)).comp (algebraMap O B)).toAlgebra
  have : IsLocalHom (algebraMap O (Ser B Unit)) := RingHom.isLocalHom_comp _ _
  have : IsScalarTower O B (Ser B Unit) := .of_algebraMap_eq' rfl
  obtain ⟨F, hF⟩ := AnalyticLocalRing.ex (O := O) (fun i => algebraMap B _ (a i) + Ser.X B () * algebraMap B _ (d i))
    fun i => add_mem (map_nonunit _ _ (m i)) (Ideal.mul_mem_right _ _ (Ser.X_mem _))
  have e (x) (k : x ∈ maximalIdeal B) : Ser.ev O (fun i => a i + x * d i) r = Ser.ev B (fun _ => x) (F r) := by
    have s (i) := add_mem (m i) (Ideal.mul_mem_right (d i) _ k)
    have := local_ev (O := O) s
    exact AlgHom.congr_fun (Ser.hom_ext _ (((Ser.ev B fun _ => x).restrictScalars O).comp F) fun i => by simp [Ser.ev_X s, hF, Ser.ev_X fun _ => k]) r
  by_contra h
  have z := zero_of_infinite (f := F r) (Set.Infinite.mono (fun x k => ⟨k.1, (e x k.1).symm.trans k.2⟩) h)
  exact ne (by simpa [z] using e 0 (zero_mem _))

theorem smooth_disc {f : Ser O σ →ₐ[O] Ser O σ} {𝔠 I 𝔭 : Ideal (Ser O σ)} (_ : IsNoetherianRing (_ ⧸ 𝔠)) (_ : IsNoetherianRing (_ ⧸ I)) (q : 𝔭.IsPrime) (m : I ≤ 𝔭)
    (l : 𝔠 ≤ I.comap f) {n} (t : Fin n → σ) (gen : ∀ i, f (Ser.X O i) = Ser.X O i ∨ ∃ j, t j = i)
    (H : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (κ : Ser O σ →ₐ[O] B) [IsLocalHom κ], 𝔠 ≤ RingHom.ker κ → ∀ x : Fin n → B, (∀ j, x j ∈ maximalIdeal B) →
      ∃ θ : Ser O σ →ₐ[O] B, I ≤ RingHom.ker θ ∧ κ = θ.comp f ∧ ∀ j, θ (Ser.X O (t j)) = x j) : SmoothAt f 𝔠 I 𝔭 := by
  have := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top q.ne_top m)
  have := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top (q.comap f).ne_top (l.trans (Ideal.comap_mono m)))
  have key {A B : Type} [CommRing A] [Algebra O A] [IsCNL A] [CommRing B] [IsCNL B] (a : Ser O σ →ₐ[O] A) (b : Ser O σ →+* B) (sa : Surjective a) (sb : Surjective b)
      (ka : 𝔠 ≤ RingHom.ker a) (kb : RingHom.ker b ≤ I) (g : A →+* B) (e : ∀ r, g (a r) = b (f r)) :
      ∃ π : Smo.PS n A →+* B, Bijective π ∧ ∀ r, π (.C r) = g r := by
    have := IsLocalHom.of_surjective b sb
    obtain ⟨π, c, x⟩ := Smo.ev g (maximalIdeal B) _ fun j => map_nonunit b _ (Ser.X_mem (t j))
    have : IsCNL (Smo.PS n A) := {}
    let κ : Ser O σ →ₐ[O] Smo.PS n A := (IsScalarTower.toAlgHom O A _).comp a
    have hκ (r) : κ r = .C (a r) := rfl
    have : IsLocalHom κ := ⟨fun r u => (MC.ThinLocus.local_onto sa).1 r (by simpa [hκ] using u.map MvPowerSeries.constantCoeff)⟩
    have sm (j) : .X j ∈ maximalIdeal (Smo.PS n A) := fun u => by simpa using u.map MvPowerSeries.constantCoeff
    obtain ⟨θ, le, θf, θt⟩ := H _ κ (fun r k => by simp [hκ, show a r = 0 from ka k]) _ sm
    replace θf (r) : θ (f r) = .C (a r) := (AlgHom.congr_fun θf r).symm
    obtain ⟨ψ, (hψ : ∀ r, _ = θ r)⟩ := exists_factor sb θ.toRingHom (kb.trans le)
    have k (r) : π (θ (f r)) = b (f r) := by rw [θf, c, e]
    refine ⟨π, ⟨LeftInverse.injective (g := ψ) fun r => (Smo.ps_ext (.id _) (ψ.comp π) sm (sa.forall.2 (by simp [c, e, hψ, θf])) (by simp [x, hψ, θt]) r).symm,
      sb.forall.2 fun r => ⟨θ r, (ser_ext b (π.comp θ.toRingHom) (fun a => by rw [← f.commutes]; exact k _) (fun i => ?_) r).symm⟩⟩, c⟩
    obtain e | ⟨j, rfl⟩ := gen i
    · rw [← e]; exact (k _).symm
    · simp [θt, x]
  obtain ⟨π, b, c⟩ := key (mkₐ O 𝔠) (Ideal.Quotient.mk I) mk_surjective mk_surjective Ideal.mk_ker.ge Ideal.mk_ker.le (Ideal.quotientMap I f.toRingHom l) fun _ => rfl
  refine Smo.of_pres q m l π b.2 (fun _ => c _) fun t ht => ⟨1, one_ne_zero, 0, ⟨by simp, by simp⟩, fun _ => rfl, fun x z => ?_⟩
  rw [b.1 (z.trans π.map_zero.symm), ht.ker.zero_mem.2, mul_zero]; rfl
end

section
variable [IsCNL A] [Algebra ℤ_[p] A] [IsLocalHom (algebraMap ℤ_[p] A)] (r : VerticalConstants.Res ℤ_[p] A)
include r

theorem exists_closed {𝔭 : Ideal A} (q : 𝔭.IsPrime) (hp : (p : A) ∉ 𝔭) {X : Set A} (c : X.Countable) :
    ∃ 𝔮 ≥ 𝔭, (∀ x ∈ X, x ∈ 𝔮 → x ∈ 𝔭) ∧ ∀ a, IntMod ℤ_[p] 𝔮 a := by
  obtain ⟨P, ⟨q, le, h⟩, mx⟩ := exists_maximal_of_wellFoundedGT (fun P : Ideal A => P.IsPrime ∧ 𝔭 ≤ P ∧ ∀ x ∈ insert (p : A) X, x ∈ P → x ∈ 𝔭) ⟨𝔭, q, le_rfl, fun _ _ => id⟩
  obtain ⟨V, _, _, _, _, π, s, rfl⟩ := exists_quot ℤ_[p] q (isCNL_of_surjective_of_nontrivial _ mk_surjective)
  have : IsLocalHom (algebraMap ℤ_[p] V) := ⟨fun a u => .of_map (algebraMap _ A) a ((IsLocalHom.of_surjective π.toRingHom s).1 _ (by simpa))⟩
  have := finite_of_le (r.map π s) fun Q k l => TripodSolutions.EqualComponents.dim_one ((c.insert (p : A)).image π) (fun Q q ne => by
    contrapose! ne
    exact eq_bot_iff.2 (s.forall.2 (mx (y := Q.comap π) ⟨inferInstance, le.trans (Ideal.ker_le_comap π), fun x m k => h x m (ne _ ⟨x, m, rfl⟩ k)⟩ (Ideal.ker_le_comap π))))
    k fun e => hp (h _ (.inl rfl) (by simpa using e.le (l (PComplete.mem_maximalIdeal p _))))
  exact ⟨_, le, fun x m => h x (.inr m), fun a => (intMod_ker π).2 (.of_finite _ _)⟩

theorem descend [IsLocalRing B] [IsNoetherianRing B] {m : A →+* B} [IsLocalHom m] (fl : m.Flat) {𝔓 : Ideal B} (q : 𝔓.IsPrime) (hp : (p : B) ∉ 𝔓) {X : Set B}
    (c : X.Countable) : ∃ 𝔔 : Ideal B, 𝔔.IsPrime ∧ 𝔓.comap m ≤ 𝔔.comap m ∧ (∀ x ∈ X, x ∈ 𝔔 → x ∈ 𝔓) ∧ ∀ a, IntMod ℤ_[p] (𝔔.comap m) a := by
  let M := Submonoid.closure (X \ 𝔓)
  have cM : (M : Set B).Countable := by
    have := (c.mono (Set.diff_subset (t := 𝔓))).to_subtype
    simp only [M, Submonoid.closure_eq_mrange]; exact Set.countable_range _
  have ex (b) (k : b ∈ M) : ∃ a ∉ 𝔓.comap m, ∀ J : Ideal A, b ∈ J.map m → a ∈ J := by
    obtain ⟨c, h⟩ := content fl b
    obtain ⟨a, x, y⟩ := SetLike.not_le_iff_exists.1 fun l => (Submonoid.closure_le (S := 𝔓.primeCompl)).2 (fun _ k => k.2) k (Ideal.map_comap_le ((h _).2 l))
    exact ⟨a, y, fun J k => (h J).1 k x⟩
  choose! g out mem using ex
  obtain ⟨𝔮, le, h, int⟩ := exists_closed r (q.comap m) (by simpa) (cM.image g)
  obtain ⟨𝔔, pr, l, d⟩ := (𝔮.map m).exists_le_prime_disjoint M (Set.disjoint_left.2 fun b x y => out b y (h _ ⟨b, y, rfl⟩ (mem b y _ x)))
  rw [Ideal.map_le_iff_le_comap] at l
  exact ⟨𝔔, pr, le_trans le l, fun x a b => by_contra fun n => Set.disjoint_left.1 d b (Submonoid.subset_closure ⟨a, n⟩), fun a => (int a).mono l⟩
end

structure Cuts (I : Ideal (Ser O σ)) (Φ : ∀ (B : Type) [CommRing B], (σ → B) → Prop) : Prop where
  cnl : IsCNL (_ ⧸ I)
  iff : ∀ {B : Type} [CommRing B] [IsCNL B] (f : Ser O σ →+* B) [IsLocalHom f], I ≤ RingHom.ker f ↔ Φ B fun i => f (Ser.X O i)

theorem Cuts.quot {I P : Ideal (Ser O σ)} {Φ} (c : Cuts I Φ) (q : P.IsPrime) (l : I ≤ P) : IsCNL (_ ⧸ P) := have := c.cnl; Smo.isCompleteNoetherianLocal_quotient_of_le l le_rfl q

variable [IsScal p O]

variable (O σ) in
theorem exists_inc : ∃ f : Ser ℤ_[p] σ →+* Ser O σ, (∀ a, f (algebraMap _ _ a) = algebraMap O _ (padicIntHom p O a)) ∧ ∀ i, f (Ser.X _ i) = Ser.X O i := by
  let := ((algebraMap O (Ser O σ)).comp (padicIntHom p O)).toAlgebra
  have := AnalyticLocalRing.sep (O := O) (B := Ser O σ)
  obtain ⟨f, h⟩ := SerAux.glue (O := ℤ_[p]) _ (Ser.X_mem (O := O) (σ := σ)) fun s => ⟨⟨(SerAux.inc O s).toRingHom.comp (MvPowerSeries.map (padicIntHom p O)),
    fun a => (congrArg (SerAux.inc O s) (MvPowerSeries.map_C _ a)).trans ((SerAux.inc O s).commutes _)⟩, by simp⟩
  exact ⟨f, f.commutes, h⟩

variable (O) in
def inc : Ser ℤ_[p] σ →+* Ser O σ := (exists_inc O σ).choose
@[simp] theorem inc_alg (a) : inc O (algebraMap _ (Ser ℤ_[p] σ) a) = algebraMap O _ (padicIntHom p O a) := (exists_inc O σ).choose_spec.1 a
@[simp] theorem inc_X (i : σ) : inc O (Ser.X ℤ_[p] i) = Ser.X O i := (exists_inc O σ).choose_spec.2 i

instance local_inc : IsLocalHom (inc (p := p) (σ := σ) O) := ⟨fun _ u => notMem_maximalIdeal.1 fun m => max_le (Q := (maximalIdeal _).comap (inc O))
  (fun a k => by rw [Ideal.mem_comap, inc_alg]; exact fun u => k ((isLocalHom_of_padicInt (padicIntHom p O)).1 a (AnalyticLocalRing.loc.1 _ u))) (fun i => by rw [Ideal.mem_comap, inc_X]; exact Ser.X_mem i) m u⟩

def IsAlg (P : Ideal (Ser O σ)) : Prop := ∀ i, IntMod ℤ_[p] (P.comap (inc O)) (Ser.X ℤ_[p] i)

theorem isAlg_ker [Algebra O B] (f : Ser O σ →ₐ[O] B) : IsAlg (RingHom.ker f) ↔ ∀ i, ((algebraMap O B).comp (padicIntHom p O)).IsIntegralElem (f (Ser.X O i)) :=
  forall_congr' fun i => by
    let := ((algebraMap O B).comp (padicIntHom p O)).toAlgebra
    rw [← inc_X (O := O)]
    exact intMod_ker ⟨f.toRingHom.comp (inc O), fun a => (congrArg f (inc_alg a)).trans (f.commutes _)⟩

variable {I₀ : Ideal (Ser ℤ_[p] σ)} {I 𝔓 : Ideal (Ser O σ)} {Φ : ∀ (B : Type) [CommRing B], (σ → B) → Prop} {X : Set (Ser O σ)}

theorem IsAlg.le {Q : Ideal (Ser O σ)} (h : IsAlg Q) (q : Q.IsPrime) (c : IsCNL (_ ⧸ Q)) [IsDomain B] (g : Ser O σ →+* B) (hp : (p : B) ≠ 0) (l : Q ≤ RingHom.ker g) :
    RingHom.ker g ≤ Q := by
  obtain ⟨V, _, _, _, _, f, s, rfl⟩ := exists_quot O q c
  obtain ⟨φ, e⟩ := exists_factor (π := f.toRingHom) s g l
  exact fun x m => (map_eq_zero_iff φ (TripodSolutions.EqualComponents.inj_of_finite (finite_of_int s fun i => ((isAlg_ker f).1 h i).of_comp) φ hp)).1 ((e x).trans m)

namespace Cuts
variable (c : Cuts I Φ) (c₀ : Cuts I₀ Φ)
include c c₀

theorem le_iff [IsCNL B] (f : Ser O σ →+* B) [IsLocalHom f] : I ≤ RingHom.ker f ↔ I₀ ≤ (RingHom.ker f).comap (inc O) := by
  rw [RingHom.comap_ker, c.iff, c₀.iff]; simp

variable (q : 𝔓.IsPrime) (le : I ≤ 𝔓)
include q le

theorem le_comap : I₀ ≤ 𝔓.comap (inc O) := by
  obtain ⟨V, _, _, _, _, f, s, rfl⟩ := exists_quot O q (c.quot q le)
  have := IsLocalHom.of_surjective f.toRingHom s
  exact (c.le_iff c₀ f.toRingHom).1 le

theorem exists_alg (hp : (p : Ser O σ) ∉ 𝔓) (cX : X.Countable) :
    ∃ 𝔔 : Ideal _, 𝔔.IsPrime ∧ I ≤ 𝔔 ∧ 𝔓.comap (inc O) ≤ 𝔔.comap (inc O) ∧ (∀ x ∈ X, x ∈ 𝔔 → x ∈ 𝔓) ∧ IsAlg 𝔔 := by
  obtain ⟨A, _, _, _, f₀, s₀, k₀, n, π₀, sπ⟩ := MC.ThinLocus.exists_pres c₀.cnl (c.le_comap c₀ q le) (q.comap _).ne_top
  obtain ⟨B, _, _, _, _, f, s, rfl⟩ := exists_quot O q (c.quot q le)
  obtain ⟨φ, (hφ : ∀ x, φ (f₀ x) = f (inc O x))⟩ := exists_factor (π := f₀.toRingHom) s₀ (f.toRingHom.comp (inc O)) k₀.le
  have := MC.ThinLocus.local_onto s
  have := MC.ThinLocus.local_alg f
  have := MC.ThinLocus.complete (p := p) (algebraMap O B)
  have := IsLocalHom.of_surjective π₀ sπ
  have := isLocalHom_of_padicInt (padicIntHom p O)
  have : IsLocalHom φ := ⟨s₀.forall.2 fun x u => (((hφ x ▸ u).of_map f _).of_map (inc O) x).map _⟩
  have (R : Type) [CommRing R] [IsCNL R] : IsCNL (MvPowerSeries (Fin n) R) := {}
  have (R : Type) [CommRing R] : IsLocalHom (algebraMap R (MvPowerSeries (Fin n) R)) := ⟨fun a u => u.map MvPowerSeries.constantCoeff⟩
  have sm (i) : φ.comp π₀ (.X i) ∈ maximalIdeal B := map_nonunit _ _ fun u => by simpa using u.map MvPowerSeries.constantCoeff
  obtain ⟨π, hπ⟩ := CA.exists_eval (R := O) _ _ sm
  let m := MvPowerSeries.map (σ := Fin n) (padicIntHom p O)
  have comm : ∀ r, φ (π₀ r) = π (m r) := series_ext (φ.comp π₀) (π.toRingHom.comp m) sm
    (DFunLike.congr_fun ((padicIntHom_unique ((π.toRingHom.comp m).comp (algebraMap ℤ_[p] _))).trans (padicIntHom_unique ((φ.comp π₀).comp (algebraMap ℤ_[p] _))).symm)) (by simp [m, hπ])
  choose a ha using fun i => sπ (f₀ (Ser.X _ i))
  have sa (i) : a i ∈ maximalIdeal _ := fun u => Ser.X_mem i ((MC.ThinLocus.local_onto s₀).1 _ (ha i ▸ u.map π₀))
  obtain ⟨r₀, h₀⟩ := AnalyticLocalRing.ex (O := ℤ_[p]) a sa
  obtain ⟨r, hr⟩ := AnalyticLocalRing.ex (O := O) _ fun i => map_nonunit m _ (sa i)
  have : IsLocalHom r.toRingHom := ⟨((Ser.isLocalHom_iff r).2 fun i => hr i ▸ map_nonunit m _ (sa i)).1⟩
  have sq : ∀ x, r (inc O x) = m (r₀ x) := ser_ext (r.toRingHom.comp (inc O)) (m.comp r₀.toRingHom) (by simp [m, MvPowerSeries.algebraMap_apply]) (by simp [hr, h₀])
  obtain rfl : f = π.comp r := Ser.hom_ext _ _ (by simp [hr, ← comm, ha, hφ])
  obtain ⟨𝔔, pr, l, h, int⟩ := descend (p := p) (m := m) (fun x => ⟨x.constantCoeff, by simp [MvPowerSeries.isUnit_iff_constantCoeff, MvPowerSeries.algebraMap_apply]⟩)
    MC.ThinLocus.flat_mvPowerSeries_map_padicInt (RingHom.ker_isPrime π) (by simpa using hp) (cX.image r)
  have e (J : Ideal _) : (J.comap r).comap (inc O) = (J.comap m).comap r₀ := by ext; simp only [Ideal.mem_comap, sq]
  replace l := (e _).le.trans ((Ideal.comap_mono l).trans (e _).ge)
  refine ⟨𝔔.comap r, pr.comap _, ?_, l, fun x k => h _ ⟨x, k, rfl⟩, fun i => ((intMod_comap r₀).2 (int _)).mono (e _).ge⟩
  obtain ⟨V, _, _, _, _, g, s, rfl⟩ := exists_quot O pr (isCNL_of_surjective_of_nontrivial _ mk_surjective)
  have := IsLocalHom.of_surjective g.toRingHom s
  exact (c.le_iff c₀ (g.toRingHom.comp r.toRingHom)).2 ((c.le_comap c₀ q le).trans l)

theorem exists_point (hp : (p : Ser O σ) ∉ 𝔓) (cX : X.Countable) (min : ∀ Q : Ideal _, Q.IsPrime → I ≤ Q → 𝔓.comap (inc O) ≤ Q.comap (inc O) → Q ≤ 𝔓 → 𝔓 ≤ Q)
    {C : Type} [Field C] [CharZero C] [IsAlgClosed C] [Algebra O C] [Algebra O A] (g : A →ₐ[O] Ser O σ) {v₀ : A →ₐ[O] C} (fv : Module.Finite O v₀.range)
    (l : RingHom.ker v₀ ≤ 𝔓.comap g) :
    ∃ z : Ser O σ →ₐ[O] C, Module.Finite O z.range ∧ 𝔓 ≤ RingHom.ker z ∧ (∀ x ∈ X, z x = 0 → x ∈ 𝔓) ∧ z.comp g = v₀ ∧ IsAlg (RingHom.ker z) := by
  obtain ⟨J, hJ⟩ : ∃ J, ∀ Q, J ≤ Q ↔ I ≤ Q ∧ 𝔓.comap (inc O) ≤ Q.comap (inc O) := ⟨I ⊔ (𝔓.comap (inc O)).map (inc O), fun Q => by rw [sup_le_iff, Ideal.map_le_iff_le_comap]⟩
  have fin : J.minimalPrimes.Finite := by
    have := c.cnl
    have := Smo.isCompleteNoetherianLocal_quotient_of_le ((hJ J).1 le_rfl).1 ((hJ 𝔓).2 ⟨le, le_rfl⟩) q
    rw [Ideal.minimalPrimes_eq_comap]; exact (minimalPrimes.finite_of_isNoetherianRing _).image _
  choose! u mem out using fun Q : Ideal _ => (SetLike.not_le_iff_exists (p := Q) (q := 𝔓)).1
  obtain ⟨𝔔, pr, a, b, h, alg⟩ := c.exists_alg c₀ q le hp ((cX.union (fin.image u).countable).insert (p : Ser O σ))
  obtain ⟨Q, ⟨⟨q', k⟩, mn⟩, lQ⟩ := Ideal.exists_minimalPrimes_le ((hJ 𝔔).2 ⟨a, b⟩)
  have ge := (min Q q' ((hJ Q).1 k).1 ((hJ Q).1 k).2 (by_contra fun n => out Q n (h _ (.inr (.inr ⟨Q, ⟨⟨q', k⟩, mn⟩, rfl⟩)) (lQ (mem Q n))))).trans lQ
  obtain ⟨B, _, _, _, _, f, s, rfl⟩ := exists_quot O pr (c.quot pr a)
  obtain ⟨N, z, -, e, o⟩ := TripodSolutions.EqualComponents.exists_num (p := p) (.of_surjective f s) (fun e => hp (h _ (.inl rfl) (by simpa))) (f.comp g) fv (fun _ m => ge (l m)) (cX.image f)
  have k : RingHom.ker f ≤ RingHom.ker (N.Λ.val.comp (z.comp f)) := fun x (m : f x = 0) => by simp [m]
  have sub := (AlgHom.range_comp_le_range (z.comp f) N.Λ.val).trans N.Λ.range_val.le
  exact ⟨_, .of_injective (Subalgebra.inclusion sub).toLinearMap (Subalgebra.inclusion_injective sub), ge.trans k,
    fun x m e => h x (.inr (.inl m)) (o _ ⟨x, m, rfl⟩ (Subtype.ext e)), AlgHom.ext e, fun i => (alg i).mono (Ideal.comap_mono k)⟩

end ArtinAllFields.EF.LocalAtP.CriticalPoints₂.Pn.Cuts
