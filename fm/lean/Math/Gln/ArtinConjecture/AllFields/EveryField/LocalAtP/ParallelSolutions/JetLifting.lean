import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.JetDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.FormalSecant.ArtinianAlgebras
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SeriesRings
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.AdicCompleteness
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA IsLocalRing Function
variable {O σ τ L : Type} [CommRing O] [CommRing L] {E : Scal O} {R R' : ArtinLocalAlgebra E.κ}

namespace Lat

theorem unit_iff_r {a : R} : IsUnit a ↔ R.r a ≠ 0 := by
  rw [← notMem_maximalIdeal, ← ker_eq_maximalIdeal R.r.toRingHom fun c => ⟨_, R.r.commutes c⟩]; rfl

theorem r_map (f : R →ₐ[E.κ] R') (a) : R'.r (f a) = R.r a := by
  simpa [sub_eq_zero] using (((Form.nil_of_r (a := a - algebraMap E.κ R (R.r a)) (by simp)).map f).map R'.r).eq_zero

theorem r_const (c : E.Λ) : R.r (algebraMap _ R c) = algebraMap _ _ c := (R.r.restrictScalars E.Λ).commutes c

structure Bdd (a : σ → R) (c : σ → E.Λ) : Prop where
  res : ∀ i, R.r (a i) = algebraMap _ _ (c i)
  fin : ∃ M : Submodule E.Λ R, M.FG ∧ ∀ i, a i ∈ M

variable {a : σ → R} {c : σ → E.Λ}

theorem Bdd.map (h : Bdd a c) (f : R →ₐ[E.κ] R') : Bdd (f ∘ a) c :=
  ⟨fun i => (r_map ..).trans (h.res i), let ⟨M, h, m⟩ := h.fin; ⟨M.map (f.restrictScalars E.Λ).toLinearMap, h.map _, fun a => ⟨_, m a, rfl⟩⟩⟩

theorem Bdd.ring (h : Bdd a c) {b : τ → R} {e} (k : Bdd b e) : ∃ B : Subalgebra E.Λ R, Module.Finite E.Λ B ∧ IsCNL B ∧ IsLocalHom (algebraMap O B) ∧
    (∀ i, a i ∈ B) ∧ (∀ i, b i ∈ B) ∧ (∀ (x : B) (c : E.Λ), R.r x = algebraMap _ _ c → (IsUnit x ↔ IsUnit c)) ∧ ∀ x : B, ∃ c : E.Λ, R.r x = algebraMap _ _ c := by
  obtain ⟨M, fM, mM⟩ := h.fin
  obtain ⟨N, fN, mN⟩ := k.fin
  let Z : Subalgebra E.Λ R := .comap (R.r.restrictScalars E.Λ) ⊥
  obtain ⟨s, fs, e⟩ := Submodule.fg_def.1 ((fM.sup fN).of_le (inf_le_left (b := Z.toSubmodule)))
  have sZ : s ⊆ Z := fun x m => (e.le (Submodule.subset_span m)).2
  have nil {x : R} {c : E.Λ} (h : R.r x = algebraMap _ _ c) : IsNilpotent (x - algebraMap _ R c) := Form.nil_of_r (by rw [map_sub, r_const, h, sub_self])
  have fin : Module.Finite E.Λ (Algebra.adjoin E.Λ s) := Algebra.finite_adjoin_of_finite_of_isIntegral fs fun x m => by
    obtain ⟨c, e⟩ := sZ m
    obtain ⟨n, z⟩ := nil e.symm
    simpa using (IsIntegral.of_pow (R := E.Λ) (x := x - algebraMap _ R c) n.succ_pos (by simp [pow_succ, z, isIntegral_zero])).add (isIntegral_algebraMap (x := c))
  have le := e.ge.trans (Algebra.span_le_adjoin E.Λ s)
  have res (x : Algebra.adjoin E.Λ s) : ∃ c : E.Λ, R.r x = algebraMap _ _ c := (Algebra.mem_bot.1 (Algebra.adjoin_le sZ x.2)).imp fun _ => Eq.symm
  generalize Algebra.adjoin E.Λ s = B at *
  have u (x : B) (c : E.Λ) (h : R.r x = algebraMap _ _ c) : IsUnit x ↔ IsUnit c := by
    refine ⟨fun u => ?_, fun u => ?_⟩
    · obtain ⟨y, e⟩ := u.exists_right_inv
      obtain ⟨d, k⟩ := res y
      exact .of_mul_eq_one d (FaithfulSMul.algebraMap_injective _ E.κ (by simpa [h, k] using congrArg (fun x : B => R.r x) e))
    · simpa using ((IsNilpotent.map_iff (f := B.val) (r := x - algebraMap _ B c) Subtype.val_injective).1 (nil h)).isUnit_add_right_of_commute
        (u.map (algebraMap _ B)) (.all _ _)
  have : IsLocalRing B := .of_isUnit_or_isUnit_one_sub_self fun x => (res x).elim fun c h =>
    (isUnit_or_isUnit_one_sub_self c).imp (u _ _ h).2 (u _ _ (by simp [h])).2
  exact ⟨B, fin, isCNL_of_finite_of_isLocalRing (algebraMap E.Λ B) (RingHom.finite_algebraMap.2 fin), ⟨fun x h => ((u _ _ (r_const _)).1 h).of_map (algebraMap O E.Λ) x⟩,
    fun i => le ⟨Submodule.mem_sup_left (mM i), _, (h.res i).symm⟩, fun i => le ⟨Submodule.mem_sup_right (mN i), _, (k.res i).symm⟩, u, res⟩

theorem cont_iff (B : Subalgebra E.Λ R) [Module.Finite E.Λ B] [IsCNL B] [TopologicalSpace τ] {u : τ → B} : IsCont B u ↔ IsCont E.Λ fun t => (u t).1 := by
  have e := radical_map_maximalIdeal (f := algebraMap E.Λ B) Algebra.IsIntegral.isIntegral
  have k : IsCont B u ↔ IsCont E.Λ u := by
    obtain ⟨m, l⟩ := Ideal.exists_pow_le_of_le_radical_of_fg e.ge (IsNoetherian.noetherian _)
    rw [isCont_self_iff, isCont_iff_of_finite]
    simp only [Ideal.smul_top_eq_map, ringJacobson_eq_maximalIdeal, Ideal.map_pow, Submodule.restrictScalars_mem]
    exact ⟨fun h n t => (h (m * n) t).mono fun _ x => Ideal.pow_right_mono l n (by rwa [← pow_mul]),
      fun h n t => (h n t).mono fun _ x => Ideal.pow_right_mono (Ideal.le_radical.trans e.le) n x⟩
  exact k.trans ⟨(·.map B.val.toLinearMap), .of_injective B.val.toLinearMap Subtype.val_injective⟩

open MvPowerSeries in
theorem lift_series [Finite σ] {pt : MvPowerSeries σ L → E.Λ} (loc : ∀ i, ¬ IsUnit (pt (X i))) {x : MvPowerSeries σ L →+* R'} (hx : Bdd x pt)
    {y : L →+* R} {c} (hy : Bdd y c) {f : R →ₐ[E.κ] R'} (onto : Surjective f) (e : ∀ a, f (y a) = x (C a)) :
    ∃ z : MvPowerSeries σ L →+* R, Bdd z pt ∧ (∀ a, z (C a) = y a) ∧ ∀ a, f (z a) = x a := by
  choose b hb using fun i => onto (x (X i))
  have rb (i) : R.r (b i) = algebraMap _ _ (pt (X i)) := by rw [← r_map f, hb, hx.res]
  obtain ⟨B, _, _, -, my, mb, u, res⟩ := hy.ring ⟨rb, _, Submodule.fg_span (Set.finite_range b), fun i => Submodule.subset_span ⟨i, rfl⟩⟩
  obtain ⟨z, c, hz, zC, zX⟩ : ∃ (z : MvPowerSeries σ L →+* R) (c : _), Bdd z c ∧ (∀ a, z (C a) = y a) ∧ ∀ i, z (X i) = b i := by
    let := (y.codRestrict B my).toAlgebra
    choose ρ hρ using res
    obtain ⟨z, hz⟩ := exists_eval (R := L) (maximalIdeal B) (fun i => ⟨b i, mb i⟩) fun i => mt (u _ _ (rb i)).1 (loc i)
    exact ⟨B.val.toRingHom.comp z.toRingHom, _, ⟨fun a => hρ (z a), B.toSubmodule, Module.Finite.iff_fg.1 ‹_›, fun a => (z a).2⟩,
      fun a => congrArg Subtype.val (z.commutes a), fun i => congrArg Subtype.val (hz i)⟩
  obtain ⟨B, _, _, -, mx, mz, u, -⟩ := hx.ring (hz.map f)
  have k := ArtinSoluble.Iwasawa.Adic.series_ext (maximalIdeal B) (F := x.codRestrict B mx) (F' := (f.toRingHom.comp z).codRestrict B mz) (fun i => mt (u _ _ (hx.res _)).1 (loc i))
    (fun a => Subtype.ext ((congrArg f (zC a)).trans (e a)).symm) fun i => Subtype.ext ((congrArg f (zX i)).trans (hb i)).symm
  have k (a) : f (z a) = x a := congrArg (fun F => (F a).1) k.symm
  exact ⟨z, ⟨fun a => by rw [← r_map f, k, hx.res], hz.fin⟩, zC, k⟩

theorem correct {P R : Type} [CommRing P] [CommRing R] [Algebra L P] {z : P →+* R} {K : Ideal R} (sq : ∀ a ∈ K, ∀ b ∈ K, a * b = 0) {n} {e : Fin n → P}
    {d : Fin n → Derivation L P P} (m : ∀ i, z (e i) ∈ K) (u : IsUnit (z (Matrix.of fun i k => d i (e k)).det)) :
    ∃ (w : P →+* R) (ε : Fin n → R), (∀ a, w a = z a - ∑ i, ε i * z (d i a)) ∧ (∀ a, ∑ i, ε i * z (d i a) ∈ K) ∧ ∀ i, w (e i) = 0 := by
  rw [z.map_det] at u
  set A := z.mapMatrix (Matrix.of fun i k => d i (e k))
  obtain ⟨ε, mε, sol⟩ : ∃ ε : Fin n → R, (∀ i, ε i ∈ K) ∧ Matrix.vecMul ε A = z ∘ e :=
    ⟨Matrix.vecMul (z ∘ e) A⁻¹, fun i => K.sum_mem (t := .univ) fun k _ => K.mul_mem_right (A⁻¹ k i) (m k), by simp [A.nonsing_inv_mul u]⟩
  let δ (a) := ∑ i, ε i * z (d i a)
  have mδ (a) : ∑ i, ε i * z (d i a) ∈ K := K.sum_mem fun i _ => K.mul_mem_right _ (mε i)
  have mul (a b) : δ (a * b) = z a * δ b + z b * δ a := by simp [δ, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]
  obtain ⟨w, hw⟩ : ∃ w : P →+* R, ∀ a, w a = z a - δ a :=
    ⟨.mk' ⟨⟨fun a => z a - δ a, by simp [δ]⟩, fun a b => by linear_combination z.map_mul a b - mul a b - sq _ (mδ a) _ (mδ b)⟩
      fun a b => by simp [δ, mul_add, Finset.sum_add_distrib, add_sub_add_comm], fun _ => rfl⟩
  exact ⟨w, ε, hw, mδ, fun i => (hw _).trans (sub_eq_zero.2 (congrFun sol i).symm)⟩

theorem newton {P : Type} [CommRing P] [Algebra L P] {z : P →+* R} {pt} (h : Bdd z pt) {K : Ideal R} (sq : ∀ a ∈ K, ∀ b ∈ K, a * b = 0) {n} {e : Fin n → P}
    {d : Fin n → Derivation L P P} (m : ∀ i, z (e i) ∈ K) (u : IsUnit (z (Matrix.of fun i k => d i (e k)).det)) :
    ∃ w : P →+* R, Bdd w pt ∧ (∀ a, w (algebraMap L P a) = z (algebraMap L P a)) ∧ (∀ a, z a - w a ∈ K) ∧ ∀ i, w (e i) = 0 := by
  obtain ⟨w, ε, hw, mδ, sol⟩ := correct sq m u
  obtain ⟨M, fg, mem⟩ := h.fin
  refine ⟨w, ⟨fun a => ?_, M ⊔ Submodule.span E.Λ (Set.range ε) * M, fg.sup ((Submodule.fg_span (Set.finite_range ε)).mul fg), fun a => ?_⟩,
    fun a => by simp only [hw, Derivation.map_algebraMap, z.map_zero, mul_zero, Finset.sum_const_zero, sub_zero], fun a => by rw [hw, sub_sub_cancel]; exact mδ a, sol⟩
  · rw [hw, map_sub, h.res, sub_eq_self, ← mul_self_eq_zero, ← map_mul, sq _ (mδ a) _ (mδ a), map_zero]
  · rw [hw]; exact Submodule.sub_mem_sup (mem a) (Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_range_self i)) (mem _))

open MvPowerSeries in
theorem lift_jacobian [IsLocalRing L] {U : Type} [CommRing U] {g : L →+* U} {pt : U →+* E.Λ} (loc : IsLocalHom pt) (j : Jacobian g (RingHom.ker pt))
    {x : U →+* R'} (hx : Bdd x pt) {y : L →+* R} {c} (hy : Bdd y c) {f : R →ₐ[E.κ] R'} (onto : Surjective f) (sq : ∀ a, f a = 0 → ∀ b, f b = 0 → a * b = 0)
    (eq : ∀ a, f (y a) = x (g a)) : ∃ z : U →+* R, Bdd z pt ∧ (∀ a, z (g a) = y a) ∧ ∀ a, f (z a) = x a := by
  obtain ⟨a, n, π, e, d, su, rfl, ze, ker, det⟩ := j
  have := pt.domain_nontrivial
  have := IsLocalHom.of_surjective π su
  obtain ⟨z, hz, zC, fz⟩ := lift_series (pt := pt ∘ π) (x := x.comp π) (fun i u => by simpa using ((u.of_map pt _).of_map π _).map constantCoeff)
    ⟨fun _ => hx.res _, hx.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩ hy onto eq
  have un {z : _ → R} (h : Bdd z (pt ∘ π)) {a} (n : pt (π a) ≠ 0) : IsUnit (z a) := unit_iff_r.2 (by simpa [h.res] using n)
  obtain ⟨w, hw, wC, fw, we⟩ := newton hz (K := RingHom.ker f) sq (fun i => by simp [fz, ze]) (un hz det)
  obtain ⟨v, rfl⟩ : ∃ v : U →+* R, v.comp π = w := ⟨_, π.liftOfRightInverse_comp _ (rightInverse_surjInv su) ⟨w, ker.trans (Ideal.span_le.2 fun r ⟨u, n, m⟩ =>
    (un hw n).mul_right_eq_zero.1 ((map_mul ..).symm.trans ((Ideal.span_le (I := RingHom.ker w)).2 (Set.range_subset_iff.2 we) m)))⟩⟩
  exact ⟨v, ⟨su.forall.2 hw.res, hw.fin.imp fun _ h => ⟨h.1, su.forall.2 h.2⟩⟩, fun a => (wC a).trans (zC a),
    su.forall.2 fun a => ((RingHom.sub_mem_ker_iff f).1 (fw a)).symm.trans (fz a)⟩

theorem onto_induction {κ : Type} [Field κ] {P : ∀ {R R' : ArtinLocalAlgebra κ}, (R →ₐ[κ] R') → Prop}
    (small : ∀ {R R' : ArtinLocalAlgebra κ} (f : R →ₐ[κ] R'), Surjective f → (∀ a, f a = 0 → ∀ b, f b = 0 → a * b = 0) → P f)
    (comp : ∀ {R Q R' : ArtinLocalAlgebra κ} (f : R →ₐ[κ] Q) (g : Q →ₐ[κ] R'), P f → P g → P (g.comp f)) {R R' : ArtinLocalAlgebra κ} {f : R →ₐ[κ] R'} (su : Surjective f) : P f := by
  have := IsArtinianRing.of_finite κ R
  obtain ⟨m, nil⟩ : ∃ m, RingHom.ker f ^ 2 ^ m ≤ ⊥ := (IsArtinianRing.isNilpotent_jacobson_bot (R := R)).imp fun m e =>
    (Ideal.pow_le_pow_right m.lt_two_pow_self.le).trans ((Ideal.pow_right_mono ((le_maximalIdeal (RingHom.ker_ne_top f)).trans (maximalIdeal_le_jacobson _)) m).trans e.le)
  induction m generalizing R' with
  | zero => exact small f su fun a z b _ => mul_eq_zero_of_left (nil (x := a) (by simpa using z)) _
  | succ m ih =>
    have le : RingHom.ker f ^ 2 ≤ RingHom.ker f := Ideal.pow_le_self two_ne_zero
    obtain ⟨Q, π, s, k⟩ := Form.exists_quot R _ (ne_top_of_le_ne_top (RingHom.ker_ne_top f) le)
    obtain ⟨g, rfl⟩ : ∃ g : Q →ₐ[κ] R', g.comp π = f := ⟨_, π.liftOfSurjective_comp s f fun a z => le ((k a).1 z)⟩
    refine comp π g (ih s ?_) (small g (.of_comp (g := π) su) (s.forall.2 fun a x => s.forall.2 fun b y => ?_))
    · rwa [Ideal.ext (I := RingHom.ker π) k, ← pow_mul, ← pow_succ']
    · rw [← map_mul, k, sq]; exact Ideal.mul_mem_mul x y

end Lat

theorem Tay.bdd [Algebra O L] (x : Tay E L R) : Lat.Bdd x.f x.pt := ⟨x.res, x.fin⟩

open Ideal.Quotient in
theorem Tay.lift [Algebra O L] {g : L →ₐ[O] Ser O τ} {𝔠 I} (x : Tay E (Ser O τ) R') [loc : IsLocalHom x.pt]
    (s : SmoothAt g 𝔠 I x.prime) (l : I ≤ x.ker) {f : R →ₐ[E.κ] R'} (onto : Function.Surjective f) {y : Tay E L R} (hy : 𝔠 ≤ y.ker)
    (e : y.map f = x.comp g) : ∃ z : Tay E _ R, I ≤ z.ker ∧ z.map f = x ∧ z.comp g = y := by
  refine Lat.onto_induction (P := fun {R R'} f => ∀ x : Tay E (Ser O τ) R', IsLocalHom x.pt → SmoothAt g 𝔠 I x.prime → I ≤ x.ker → ∀ y : Tay E L R, 𝔠 ≤ y.ker →
    y.map f = x.comp g → ∃ z : Tay E _ R, I ≤ z.ker ∧ z.map f = x ∧ z.comp g = y) ?_ ?_ onto x loc s l y hy e
  · intro R R' f onto sq x loc s l y hy e
    have := s.cnl
    obtain ⟨z, hz, zg, fz⟩ := Lat.lift_jacobian (g := Ideal.quotientMap I g.toRingHom s.le) (pt := Ideal.Quotient.lift I x.pt.toRingHom s.mem)
      (x := Ideal.Quotient.lift I x.f.toRingHom l) (y := Ideal.Quotient.lift 𝔠 y.f.toRingHom hy) (c := fun a => y.pt a.out)
      ⟨mk_surjective.forall.2 fun a u => (u.of_map x.pt a).map _⟩ ((congrArg _ (Ideal.ker_quotient_lift _ s.mem)).mpr s.jac)
      ⟨mk_surjective.forall.2 x.res, x.fin.imp fun _ h => ⟨h.1, mk_surjective.forall.2 h.2⟩⟩
      ⟨fun a => by nth_rw 1 [← mk_out a]; exact y.res _, y.fin.imp fun _ h => ⟨h.1, mk_surjective.forall.2 h.2⟩⟩ onto sq
      (mk_surjective.forall.2 fun a => congrArg (·.f a) e)
    exact ⟨⟨⟨z.comp (Ideal.Quotient.mk I), fun c => by rw [← g.commutes, ← y.f.commutes]; exact zg (Ideal.Quotient.mk 𝔠 _)⟩, x.pt,
      fun a => hz.res (Ideal.Quotient.mk I a), hz.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩, fun a m => (congrArg z (eq_zero_iff_mem.2 m)).trans z.map_zero,
      Tay.ext (AlgHom.ext fun a => fz (Ideal.Quotient.mk I a)) rfl, Tay.ext (AlgHom.ext fun a => zg (Ideal.Quotient.mk 𝔠 a)) (congrArg Tay.pt e).symm⟩
  · intro R Q R' f k hf hk x loc s l y hy e
    obtain ⟨x, l₁, rfl, e₁⟩ := hk x loc s l (y.map f) (fun a m => (congrArg f (hy m)).trans (map_zero f)) e
    obtain ⟨x, l₂, rfl, e₂⟩ := hf x loc s l₁ y hy e₁.symm
    exact ⟨x, l₂, rfl, e₂⟩

theorem Tay.exists_ring (x : Tay E (Ser O σ) R) [IsLocalHom x.pt] : ∃ (B : Subalgebra E.Λ R) (g : Ser O σ →ₐ[O] B),
    Module.Finite E.Λ B ∧ IsCNL B ∧ IsLocalHom g ∧ ∀ a, g a = x.f a :=
  let ⟨B, f, c, _, m, _, u, _⟩ := x.bdd.ring x.bdd
  ⟨B, x.f.codRestrict (B.restrictScalars O) m, f, c, ⟨fun a h => ((u _ _ (x.res a)).1 h).of_map x.pt a⟩, fun _ => rfl⟩

variable [IsCNL O]

theorem Tay.existsUnique (f : Ser O σ →ₐ[O] E.Λ) [IsLocalHom f] {a : σ → R} (r : ∀ i, R.r (a i) = algebraMap _ _ (f (Ser.X O i)))
    (fin : (Submodule.span E.Λ (Set.range a)).FG) : ∃! x : Tay E (Ser O σ) R, x.pt = f ∧ ∀ i, x.f (Ser.X O i) = a i := by
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have b : Lat.Bdd a _ := ⟨r, _, fin, fun i => Submodule.subset_span ⟨i, rfl⟩⟩
    obtain ⟨B, _, _, _, m, -, u, res⟩ := b.ring b
    choose ρ hρ using res
    obtain ⟨g, hg⟩ := AnalyticLocalRing.ex (O := O) (B := B) (fun i => ⟨a i, m i⟩) fun i h => Ser.X_mem i (((u _ _ (r i)).1 h).of_map f _)
    have inj := FaithfulSMul.algebraMap_injective E.Λ E.κ
    let φ : B →ₐ[O] E.Λ := ⟨.mk' ⟨⟨ρ, inj (by simp only [← hρ]; simp)⟩, fun _ _ => inj (by simp [← hρ])⟩ fun _ _ => inj (by simp [← hρ]),
      fun c => inj ((hρ _).symm.trans (Lat.r_const _))⟩
    exact ⟨⟨(B.val.restrictScalars O).comp g, φ.comp g, fun _ => hρ _, B.toSubmodule, Module.Finite.iff_fg.1 ‹_›, fun a => (g a).2⟩,
      (Ser.hom_ext f (φ.comp g) fun i => inj (by rw [← r, AlgHom.comp_apply, hg]; exact hρ ⟨_, m i⟩)).symm, fun i => congrArg Subtype.val (hg i)⟩
  · rintro x y ⟨rfl, hx⟩ ⟨e, hy⟩
    obtain ⟨B, _, _, _, m, m', u, -⟩ := x.bdd.ring y.bdd
    let g : Ser O σ →ₐ[O] B := x.f.codRestrict (B.restrictScalars O) m
    have : IsLocalHom g := ⟨fun a h => ((u _ _ (x.res a)).1 h).of_map x.pt a⟩
    have k := Ser.hom_ext g (y.f.codRestrict (B.restrictScalars O) m') fun i => Subtype.ext ((hx i).trans (hy i).symm)
    exact Tay.ext (AlgHom.ext fun a => congrArg (fun F => (F a).1) k) e.symm

omit [IsCNL O] in
theorem Lat.exists_scal [IsCNL L] [IsDomain L] [CharZero L] [Algebra O L] (l : IsLocalHom (algebraMap O L)) {P : Polynomial L} (m : P.Monic) :
    ∃ (E : Scal O) (f : L →ₐ[O] E.Λ), IsLocalHom f ∧ Injective f ∧ f.Finite ∧ (P.map f.toRingHom).Splits := by
  classical
  obtain ⟨κ, _, _, _, inj⟩ : ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (_ : Algebra L κ), Injective (algebraMap L κ) :=
    ⟨AlgebraicClosure (FractionRing L), inferInstance, inferInstance, inferInstance,
      (algebraMap (FractionRing L) (AlgebraicClosure (FractionRing L))).injective.comp (IsFractionRing.injective L _)⟩
  have := charZero_of_injective_algebraMap inj
  let Λ := Algebra.adjoin L (P.rootSet κ)
  have fin : Module.Finite L Λ := Algebra.finite_adjoin_of_finite_of_isIntegral (P.rootSet_finite κ) fun x h => ⟨P, m, (Polynomial.mem_rootSet'.1 h).2⟩
  have := isCNL_of_finite_of_isDomain _ (RingHom.finite_algebraMap.2 fin)
  have inj : Injective (algebraMap L Λ) := .of_comp (f := Subtype.val) inj
  have loc := (RingHom.finite_algebraMap.2 fin).to_isIntegral.isLocalHom inj
  let := ((algebraMap L Λ).comp (algebraMap O L)).toAlgebra
  have : IsLocalHom (algebraMap O Λ) := ⟨fun a u => l.1 _ (loc.1 _ u)⟩
  refine ⟨⟨Λ, κ⟩, ⟨algebraMap L Λ, fun _ => rfl⟩, ⟨loc.1⟩, inj, RingHom.finite_algebraMap.2 fin,
    .of_splits_map_of_injective (i := algebraMap Λ κ) Subtype.val_injective (IsAlgClosed.splits _) fun a h => ⟨⟨a, Algebra.subset_adjoin ?_⟩, rfl⟩⟩
  rw [Polynomial.map_map] at h
  exact Multiset.mem_toFinset.2 h

theorem Lat.exists_scal_ser {p : ℕ} [Fact p.Prime] (hp : (p : O) ∈ maximalIdeal O) {𝔭 : Ideal (Ser O σ)} [q : 𝔭.IsPrime] [IsNoetherianRing (_ ⧸ 𝔭)]
    (h : (p : Ser O σ) ∉ 𝔭) {P : Polynomial (Ser O σ)} (m : P.Monic) :
    ∃ (E : Scal O) (f : Ser O σ →ₐ[O] E.Λ), IsLocalHom f ∧ RingHom.ker f = 𝔭 ∧ f.Finite ∧ (P.map f.toRingHom).Splits := by
  have := Ser.isCompleteNoetherianLocal_series_quotient q.ne_top
  have mk := IsLocalHom.of_surjective (Ideal.Quotient.mk 𝔭) Ideal.Quotient.mk_surjective
  have loc : IsLocalHom (algebraMap O (_ ⧸ 𝔭)) := ⟨fun a u => (AnalyticLocalRing.loc (B := Ser O σ)).1 a (mk.1 _ u)⟩
  have : CharZero (_ ⧸ 𝔭) := (CharP.exists' _).resolve_right fun ⟨l, pr, _⟩ => hp <| loc.1 _ <| by
    rw [map_natCast, CharP.isUnit_natCast_iff pr.1, ← CharP.cast_eq_zero_iff (_ ⧸ 𝔭)]
    exact mt Ideal.Quotient.eq_zero_iff_mem.1 h
  obtain ⟨E, f, l, inj, fin, sp⟩ := exists_scal loc (m.map (Ideal.Quotient.mk 𝔭))
  rw [Polynomial.map_map] at sp
  exact ⟨E, f.comp (Ideal.Quotient.mkₐ O 𝔭), ⟨fun a u => mk.1 a (l.1 _ u)⟩, Ideal.ext fun a => (map_eq_zero_iff f inj).trans Ideal.Quotient.eq_zero_iff_mem,
    fin.comp (.of_surjective _ Ideal.Quotient.mk_surjective), sp⟩

end ArtinAllFields.EF.LocalAtP
