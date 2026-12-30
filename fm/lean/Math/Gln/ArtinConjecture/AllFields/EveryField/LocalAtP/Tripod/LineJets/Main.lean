import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.LineJets.JetLimits
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.LineJets.JetLifts
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions.LineJets
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing Function
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ} {S : D.K.Lev}
  {J B B' Ω ι : Type} [Fintype J] [CommRing B] [CommRing B'] [CommRing Ω] {d : Exp J n} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O} {R : ArtinLocalAlgebra E.κ}
  {z : PlainUniversalRing O D J n →ₐ[O] E.Λ} {x : Tay E (PlainUniversalRing O D J n) R} {P : Polynomial (𝕋 O D.K n)} {s t : 𝕋 O D.K n} {a b a' b' : PlainUniversalRing O D J n}
local notation "hk₁" => hk O D d (1 : Equiv.Perm (Fin (n + 1)))

variable (d) in
def line (N : WildPrime D.K → Mat n B) (P : Pl D J n B) (f : B →+* B') (c : B') : Pl D J n B' := reframe d (fun v => c • (N v).map f) (P.map f)
theorem line_map {N} {P : Pl D J n B} {f : B →+* B'} {c} (g : B' →+* Ω) : (line d N P f c).map g = line d N P (g.comp f) (g c) := by
  simp only [line, reframe_map, smul_map]; rfl

section
variable (d π) (L : Loc D.K n B) (l : J → B) (N : WildPrime D.K → Mat n B) (u : B)
structure IsLine : Prop where
  flag : Flagged 1 L
  sq : ∀ v, scaledMul d L.t l (N v) (N v) = 0
  keep : ∀ {B' : Type} [CommRing B'] (f : B →+* B') (c : B') (v : WildPrime D.K) (g i k), Out (up v.1) i k ∨ i = k →
    conj d (f ∘ L.t) (f ∘ l) (c • (N v).map f) ((L.c v g).y.map f) i k = f ((L.c v g).y i k)
structure IsSwap : Prop where
  flag : Flagged 1 L
  sq : ∀ v, scaledMul d L.t l (N v) (N v) = 0
  comm : ∀ v g, scaledMul d L.t l (N v) (L.c v g).y = scaledMul d L.t l (L.c v g).y (N v)
  carry : ∀ {B' : Type} [CommRing B'] (f : B →+* B') (c : B'), c * f u = 1 → ∀ v : WildPrime D.K, ∀ y ∈ tri n B' (up v.1), ∀ i k, Out (up v.1) i k ∨ i = k →
    conj d (f ∘ L.t) (f ∘ l) (c • (N v).map f) y (π i) (π k) = y i k
variable {d π L l N u}
theorem IsLine.map (h : IsLine d L l N) (f : B →+* B') : IsLine d (L.map f) (f ∘ l) fun v => (N v).map f :=
  ⟨isFlaggedInOrder_map h.flag f, fun v => sq_map f (h.sq v), fun g => h.keep (g.comp f)⟩
theorem IsSwap.map (h : IsSwap d π L l N u) (f : B →+* B') : IsSwap d π (L.map f) (f ∘ l) (fun v => (N v).map f) (f u) :=
  ⟨isFlaggedInOrder_map h.flag f, fun v => sq_map f (h.sq v), fun v g => (map_scaledMul f).symm.trans (by rw [h.comm]; exact map_scaledMul f), fun g => h.carry (g.comp f)⟩
theorem IsLine.isFlaggedInOrder_line {P : Pl D J n B} (h : IsLine d P.toLoc P.l N) (f : B →+* B') (c) : Flagged 1 (line d N P f c).toLoc :=
  have fl := isFlaggedInOrder_map h.flag f
  ⟨fl.w, fun v g i k o => (h.keep f c v g i k (.inl o)).trans (fl.tri v g i k o), fun v g i => (h.keep f c v g i i (.inr rfl)).trans (fl.chr v g i)⟩
theorem IsSwap.δ (h : IsSwap d π L l N u) (ok : d.Ok) {c} (e : c * u = 1) (v g i) : L.δ v g (π i) = L.δ v g i := by
  rw [← h.flag.chr, ← h.flag.chr]
  exact (congrFun₂ (conj_comm (a := c) ok (h.sq v) (h.comm v g)) _ _).symm.trans (h.carry (.id _) c e v (L.c v g).y (h.flag.tri v g) i i (.inr rfl))

theorem carry_of {t} {N : Mat n B} {up i k i' k'} (h : ∀ y ∈ tri n B up, scaledMul d t l (u • 1 - N) (scaledMul d t l y (u • 1 + N)) i' k' = u ^ 2 * y i k)
    (f : B →+* B') {c} (e : c * f u = 1) {y} (m : y ∈ tri n B' up) : conj d (f ∘ t) (f ∘ l) (c • N.map f) y i' k' = y i k := by
  refine (lin_eq ..).trans (.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_) (lin_eq .id y i k).symm)
  by_cases o : Out up a b
  · simp [m a b o]
  have k (y) : conj d (f ∘ t) (f ∘ l) (c • N.map f) (Matrix.map y f) = c • c • (scaledMul d t l (u • 1 - N) (scaledMul d t l y (u • 1 + N))).map f := by
    rw [map_scaledMul, map_scaledMul, ← dmul_smul_left, ← dmul_smul_right, ← dmul_smul_right]
    simp [conj, Matrix.map_add, Matrix.map_sub, smul_map, smul_sub, smul_smul, e]
  rw [show Matrix.single a b 1 = (Matrix.single a b 1).map f by simp, k]
  simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, LinearMap.id_apply,
    h (.single a b 1) fun i k q => Matrix.single_apply_of_ne _ _ _ _ _ fun e => o (e.1 ▸ e.2 ▸ q), map_mul, map_pow]
  rw [← mul_assoc c, ← sq, ← mul_assoc (c ^ 2), ← mul_pow, e, one_pow, one_mul]
end

variable (S d z) in
def IsPro [Algebra E.κ Ω] (F : PlainUniversalRing O D J n →+* Ω) : Prop := ∀ (R : ArtinLocalAlgebra E.κ) (g : Ω →ₐ[E.κ] R), ∃ y : Tay E _ R, Near S d z y ∧ ⇑y.f = g ∘ F

theorem exists_cover [Finite ι] (f : MvPolynomial ι E.κ →ₐ[E.κ] R) (nil : ∀ i, IsNilpotent (f (.X i))) : ∃ (Ω : Type) (_ : CommRing Ω) (_ : IsCNL Ω) (_ : IsDomain Ω)
    (_ : Algebra E.κ Ω) (ψ : MvPolynomial ι E.κ →ₐ[E.κ] Ω) (g : Ω →ₐ[E.κ] R), Injective ψ ∧ Surjective g ∧ g.comp ψ = f := by
  obtain ⟨t, ht⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra E.κ R).FG)
  obtain ⟨g, -, e⟩ := exists_ev (Algebra.ofId E.κ R) (Sum.elim (fun i => f (.X i)) fun a : t => a.1 - algebraMap _ _ (R.r a))
    (Sum.forall.2 ⟨fun i => ((nil i).map R.r).eq_zero, by simp⟩)
  exact ⟨MvPowerSeries (ι ⊕ t) E.κ, _, {}, NoZeroDivisors.to_isDomain _, _, (MvPolynomial.coeToMvPowerSeries.algHom E.κ).comp (MvPolynomial.rename .inl), g,
    (MvPolynomial.coe_injective _ _).comp (MvPolynomial.rename_injective _ Sum.inl_injective),
    fun a => Algebra.adjoin_le (S := g.range) (fun a m => ⟨.X (.inr ⟨a, m⟩) + algebraMap _ _ (R.r a), by simp [e]⟩) (ht.ge (x := a) trivial),
    MvPolynomial.algHom_ext (by simp [e])⟩

variable (ok : d.Ok)
include ok

theorem exists_pro [Finite ι] (h : Near S d z x) (sm : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.K.G) (plainSolutionIdeal O d D.K.G S) (RingHom.ker z)) (Φ : Fam d x ι) :
    ∃ (Ω : Type) (_ : CommRing Ω) (_ : IsCNL Ω) (_ : IsDomain Ω) (_ : Algebra E.κ Ω) (ψ : MvPolynomial ι E.κ →+* Ω) (g : Ω →ₐ[E.κ] R) (F : _ →+* Ω), IsPro S d z F ∧
      Injective ψ ∧ ⇑Φ.f = g ∘ ψ ∧ ⇑x.f = g ∘ F ∧ ((uP O D J n).map F).toLoc = Φ.L.map ψ ∧ ((uP O D J n).map F).l = ψ ∘ Φ.l := by
  obtain ⟨Ω, _, _, _, _, ψ, g, inj, su, e⟩ := exists_cover Φ.f Φ.nil
  obtain ⟨F, hF, k⟩ := limit (fun R (g : Ω →ₐ[E.κ] R) y => Near S d z y ∧ y.sol.toLoc = Φ.L.map (g.comp ψ) ∧ y.sol.l = g.comp ψ ∘ Φ.l)
    (fun _ _ f _ _ q => ⟨q.1.map f, (congrArg (Loc.map f) q.2.1 :), (congrArg (f ∘ ·) q.2.2 :)⟩)
    (fun _ _ f g _ su q => q.1.lift ok sm su (Φ.loc.map ok (g.comp ψ).toRingHom (·.map ((g.comp ψ).restrictScalars E.Λ).toLinearMap)) q.2.1.symm q.2.2.symm)
    ⟨h, by rw [e, Φ.map], by rw [e, Φ.map_l]⟩ su
  refine ⟨Ω, _, ‹_›, ‹_›, _, ψ, g, F, fun R g => (k R g).imp fun _ q => ⟨q.1.1, q.2⟩, inj, e ▸ rfl, hF, ?_, funext fun a => sep g fun R g => ?_⟩
  · refine LeftInverse.injective Rep.loc_of_co (funext fun a => sep g fun R g => ?_)
    obtain ⟨y, ⟨-, q, -⟩, e⟩ := k R g
    rw [Tay.sol, e] at q
    rw [← Rep.loc_co_map, ← Rep.loc_co_map]; exact congrArg (·.co a) q
  · obtain ⟨y, q, e⟩ := k R g
    exact (congrFun e _).symm.trans (congrFun q.2.2 a)

theorem IsPro.turn [IsCNL Ω] [IsDomain Ω] [Algebra E.κ Ω] {F : _ →+* Ω} (pro : IsPro S d z F) {N} (li : IsLine d ((uP O D J n).map F).toLoc ((uP O D J n).map F).l N)
    (h : IsFn S d 1 (RingHom.ker z) P s t a b) (g : Ω →ₐ[E.κ] R) :
    ∃ u, ∀ c, R.r c = 0 → ∀ y : Tay E _ R, y.sol = line d N ((uP O D J n).map F) g.toRingHom c → y.f a = y.f b * u := by
  have : IsCNL (MvPowerSeries Unit Ω) := {}
  obtain ⟨L, hL⟩ : ∃ L : Pl D J n (MvPowerSeries Unit Ω), ∀ (R : ArtinLocalAlgebra E.κ) (g : _ →ₐ[E.κ] R),
    L.map g = line d N ((uP O D J n).map F) (g.toRingHom.comp MvPowerSeries.C) (g (.X ())) := ⟨line d N ((uP O D J n).map F) MvPowerSeries.C (.X ()), fun _ g => line_map g.toRingHom⟩
  have ex (R : ArtinLocalAlgebra E.κ) (g : MvPowerSeries Unit Ω →ₐ[E.κ] R) : ∃ y, Near S d z y ∧ y.sol = L.map g ∧ ∀ s, y.f (hk₁ s) = g (.C (F (hk₁ s))) := by
    obtain ⟨x, hx, e⟩ := pro R (g.comp (IsScalarTower.toAlgHom E.κ Ω _))
    obtain ⟨y, hy, q⟩ := hx.exists_reframe ok (N := fun v => (N v).map (g.toRingHom.comp MvPowerSeries.C)) (a := g (.X ()))
      (by rw [Tay.sol, show ⇑x.f = g.toRingHom.comp MvPowerSeries.C ∘ F from e]; exact (li.map (g.toRingHom.comp MvPowerSeries.C)).sq)
      ((ker_r (R.r.comp g)).ge (x := .X ()) (by simp [MvPowerSeries.isUnit_iff_constantCoeff]))
    exact ⟨y, hy, by rw [q, hL, Tay.sol, e]; rfl, fun s => (hx.hk_eq ok (by rw [q]; rfl) s).trans (congrFun e _)⟩
  choose y near sol hec using ex
  have un {R g y'} (e : (y R g).sol = Tay.sol y') : y R g = y' := RealPair.sol_ext (by rw [(near R g).pt]; exact (near R g).loc) e
  have nat {R R' : ArtinLocalAlgebra E.κ} (f : R →ₐ[E.κ] R') (g) : y R' (f.comp g) = (y R g).map f := un (by rw [RealPair.sol_map, sol, sol]; rfl)
  obtain ⟨r, -⟩ := exists_ev (R := Form.base E.κ) (R.r.comp g) (fun _ : Unit => 0) fun _ => rfl
  obtain ⟨G, -, hG⟩ := limit (fun R g y' => y R g = y') (fun _ _ f g _ e => e ▸ nat f g) (fun _ _ f g _ _ e => ⟨_, rfl, (nat f g).symm.trans e⟩) (g := r) rfl fun c => ⟨_, r.commutes c⟩
  simp only [exists_eq_left', funext_iff, comp_apply] at hG
  obtain ⟨u, e, -, root⟩ := value h G (fun a m => sep r fun R g => (hG R g a).symm.trans (((near R g).fl_le_jet_ker (by rw [sol, hL]; exact li.isFlaggedInOrder_line ..) m).trans (map_zero g).symm))
    fun b n => by_contra fun u => ((near _ r).unit.2 n).ne_zero ((hG _ r b).trans ((ker_r r).ge u))
  rw [show G.comp (hk₁).toRingHom = MvPowerSeries.C.comp (F.comp (hk₁).toRingHom) from RingHom.ext fun s => sep r fun R g => (hG R g _).symm.trans (hec R g s),
    ← Polynomial.eval₂_map] at root
  obtain ⟨u, rfl⟩ := const_of_root ⟨_, h.monic.map _, root⟩
  refine ⟨g u, fun c nil y' q => ?_⟩
  obtain ⟨f, fC, fX⟩ := exists_ev g (fun _ : Unit => c) fun _ => nil
  obtain rfl : y R f = y' := un (by rw [q, sol, hL, fX, show f.toRingHom.comp MvPowerSeries.C = g.toRingHom from RingHom.ext fC])
  rw [hG, hG, e, map_mul, fC]

theorem exists_generic [IsDomain Ω] [CharZero Ω] (F : PlainUniversalRing O D J n →+* Ω) (l : plainSolutionIdeal O d D.K.G S ≤ RingHom.ker F) :
    ∃ (E : Scal O) (z : PlainUniversalRing O D J n →ₐ[O] E.Λ) (i : Ω →+* E.κ), IsLocalHom z ∧ z.Finite ∧ RingHom.ker z = RingHom.ker F ∧ Injective i ∧ ∀ a, algebraMap _ _ (z a) = i (F a) := by
  obtain ⟨κ, _, _, i, inj⟩ : ∃ (κ : Type) (_ : Field κ) (_ : IsAlgClosed κ) (i : Ω →+* κ), Injective i :=
    ⟨AlgebraicClosure (FractionRing Ω), inferInstance, inferInstance, (algebraMap (FractionRing Ω) _).comp (algebraMap Ω _),
      (algebraMap (FractionRing Ω) (AlgebraicClosure (FractionRing Ω))).injective.comp (IsFractionRing.injective Ω _)⟩
  have := RingHom.ker_isPrime F
  have := Std.isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S) ⟨ok, .inl rfl⟩
  have := Smo.isCompleteNoetherianLocal_quotient_of_le l le_rfl ‹_›
  have mk := IsLocalHom.of_surjective (Ideal.Quotient.mk (RingHom.ker F)) Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap O (_ ⧸ RingHom.ker F)) := ⟨fun a u => (AnalyticLocalRing.loc (B := PlainUniversalRing O D J n)).1 a (mk.1 _ u)⟩
  have := (RingHom.charZero_iff inj).1 ‹_›
  let := (i.comp F.kerLift).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (_ ⧸ RingHom.ker F) κ).2 (inj.comp F.kerLift_injective)
  exact ⟨⟨_ ⧸ RingHom.ker F, κ⟩, Ideal.Quotient.mkₐ O _, i, ⟨mk.1⟩, .of_surjective _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, inj, fun _ => rfl⟩

theorem Near.value (hx : Near S d z x) (h : IsFn S d π (RingHom.ker z) P s t a b) {Q : Pl D J n B} {N} {f : B →+* R} {μ} {c : B} (fl : Flagged 1 Q.toLoc)
    (e : x.sol.toLoc = (line d N Q f μ).toLoc) (el : x.sol.l = f ∘ Q.l) (sq : ∀ v, Q.mul d (N v) (N v) = 0) (r : R.r (f c) = R.r μ)
    (δ : ∀ v g i, R.r (f (Q.δ v g (π i))) = R.r (f (Q.δ v g i)))
    (ca : ∀ (v : WildPrime D.K) (g i k), Out (up v.1) i k ∨ i = k → conj d Q.t Q.l (c • N v) (Q.c v g).y (π i) (π k) = (Q.c v g).y i k) :
    ∃ w, R.r w = algebraMap _ _ (z a) / algebraMap _ _ (z b) ∧ x.f (hk₁ s) = w * x.f (hk₁ t) ∧ P.eval₂ (x.f.comp hk₁).toRingHom w = 0 := by
  obtain ⟨y, hy, q⟩ := hx.exists_reframe ok (N := fun v => (N v).map f) (a := f c - μ) (fun v => by rw [Pl.mul, e, el]; exact sq_map f (sq v)) (by rw [map_sub, r, sub_self])
  have par : y.sol.toPar = Q.toPar.map f := by rw [q]; exact (congrArg Loc.toPar e :)
  have com (v g) : (y.sol.c v g).y = (conj d Q.t Q.l (c • N v) (Q.c v g).y).map f := by
    rw [conj_map, smul_map, ← add_sub_cancel μ (f c), ← conj_conj ok (sq_map f (sq v)), q]
    show conj d x.sol.t x.sol.l _ (x.sol.c v g).y = _
    rw [e, el]; rfl
  have fl := isFlaggedInOrder_map fl f
  obtain ⟨y', hy', le, hec⟩ := hy.exists_perm (π := π) ok (by rw [par]; exact δ) (by rw [par]; exact fl.w)
    (fun v g i k o => by rw [com, Matrix.map_apply, ca v g i k (.inl o)]; exact fl.tri v g i k o)
    fun v g i => by rw [com, par, Matrix.map_apply, ca v g i i (.inr rfl)]; exact fl.chr v g i
  replace hec (s) := (hec s).trans (hx.hk_eq ok (by rw [q]; rfl) s)
  obtain ⟨w, e, st, root⟩ := LineJets.value h y'.f.toRingHom le fun _ => hy'.unit.2
  refine ⟨w, ?_, by rw [← hec, ← hec]; exact st, .trans (congrArg (P.eval₂ · w) (by exact RingHom.ext fun s => (hec s).symm)) root⟩
  rw [← hy'.pt, ← y'.res, ← y'.res, show y'.f a = y'.f b * w from e, map_mul, mul_div_cancel_left₀ _ (Lat.unit_iff_r.1 (hy'.unit.2 h.ne))]

open Polynomial in
theorem exists_loc {L : Loc D.K n R[X]} {l} (k : IsPlainLocalData d D.K.G E.Λ L l) {L₀ : Loc D.K n E.κ} (r : L₀.map C = L.map (mapRingHom R.r.toRingHom))
    (rl : ∀ j, ∃ c, C c = (l j).map R.r.toRingHom) : ∃ (B : ArtinLocalAlgebra E.κ) (i : B →ₐ[E.κ] R[X]) (L' : Loc D.K n B) (l' : J → B),
      (∀ r, ∃ b, i b = C r) ∧ L'.map i = L ∧ i ∘ l' = l ∧ IsPlainLocalData d D.K.G E.Λ L' l' := by
  obtain ⟨B, i, inj, su, ex⟩ := exists_sub k.fg (Sum.forall.2 ⟨fun a => ⟨L₀.co a, by rw [← Rep.loc_co_map, r, Rep.loc_co_map]; rfl⟩, rl⟩)
  choose c e using ex
  obtain ⟨L, rfl⟩ : ∃ L' : Loc D.K n B, L'.map i = L := ⟨.of fun a => c (.inl a), by simp only [Rep.loc_map_of, e, Sum.elim_inl, Rep.loc_of_co]⟩
  obtain ⟨l, rfl⟩ : ∃ l' : J → B, i ∘ l' = l := ⟨fun a => c (.inr a), funext fun a => e _⟩
  have : IsLocalHom i.toRingHom := ⟨fun b u => Lat.unit_iff_r.2 (isUnit_C.1 (map_r i b ▸ u.map (mapRingHom R.r.toRingHom))).ne_zero⟩
  exact ⟨B, i, L, l, su, rfl, rfl, .of_maps (A := fun _ => E.Λ) ok (fun _ : Unit => i.toRingHom) (fun e => inj (e ()))
    (fun c => .of_injective (i.restrictScalars E.Λ).toLinearMap inj (c ())) (fun v g => ok.unit_of_map i.toRingHom (k.unit_c v g)) fun _ => k⟩

variable (hx : Near S d z x) (sm : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.K.G) (plainSolutionIdeal O d D.K.G S) (RingHom.ker z))
include hx sm

open Polynomial in
theorem Near.exists_line {N : WildPrime D.K → Mat n R} {Q} (eQ : x.sol = Q) (sq : ∀ v, Q.mul d (N v) (N v) = 0)
    (co : ∀ v g, (Q.mul d (N v) (Q.c v g).y).map R.r.toRingHom = (Q.mul d (Q.c v g).y (N v)).map R.r.toRingHom) :
    ∃ (B : ArtinLocalAlgebra E.κ) (i : B →ₐ[E.κ] R[X]) (y : Tay E _ B), Near S d z y ∧ y.sol.toLoc.map i = (line d N Q C X).toLoc ∧ i ∘ y.sol.l = C ∘ Q.l ∧
      ∀ a, (i (y.f a)).eval 0 = x.f a := by
  have s := hx.isPlainSolution_jet ok
  have u : x.sol.Units d := (ok.units Pl.uP_mem').map x.f.toRingHom
  rw [eQ] at s u
  have k : IsPlainSolution d D.K.G E.Λ S (line d N Q C X) := isPl_reframe_of_sq_eq_zero ok (s.map ok C (·.map (CAlgHom (R := E.Λ)).toLinearMap) u.j) fun v => sq_smul (sq_map C (sq v))
  obtain ⟨B, i, L, l, su, e, el, k⟩ := exists_loc ok k.toIsPlainLocalData (L₀ := Q.toLoc.map R.r) (by
    show _ = ((line d N Q C X).map (mapRingHom R.r.toRingHom)).toLoc
    rw [line_map, mapRingHom_comp_C]
    refine Loc.ext rfl rfl rfl (funext₂ fun v g => El.ext (conj_comm (a := mapRingHom R.r.toRingHom X) (y := (Q.c v g).y.map (C.comp R.r.toRingHom)) ok (sq_map (C.comp R.r.toRingHom) (sq v)) ?_).symm
      (funext fun j => (congrArg (C.comp R.r.toRingHom) (congrFun (s.c_e v g) j)).trans (C.comp R.r.toRingHom).map_zero))
    rw [← map_scaledMul, ← map_scaledMul]; exact congrArg (Matrix.map · C) (co v g)) fun j => ⟨_, (map_C _).symm⟩
  let ev := (aeval (R := R) (0 : R)).restrictScalars E.κ
  have z : (line d N Q C X).map ev.toRingHom = x.sol := by
    rw [line_map, show ev.toRingHom.comp C = .id _ from RingHom.ext fun _ => eval_C, show ev.toRingHom X = 0 from eval_X, eQ]
    simp only [line, zero_smul]; exact reframe_zero ok s
  obtain ⟨y, ⟨hy, rfl, rfl⟩, m⟩ := hx.lift ok sm (f := ev.comp i) (fun r => (su r).imp fun b e => (congrArg ev e).trans eval_C) k
    (by rw [← z]; exact congrArg (Loc.map ev) e) (by rw [← z]; exact congrArg (ev ∘ ·) el)
  exact ⟨B, i, y, hy, e, el, fun a => congrArg (·.f a) m⟩

open Polynomial in
theorem Near.swap (h : IsFn S d 1 (RingHom.ker z) P s t a b) (h' : IsFn S d π (RingHom.ker z) P s t a' b') {Q} (eQ : x.sol = Q) (fl : Flagged 1 Q.toLoc) {N u}
    (sw : IsSwap d π (Q.toLoc.map R.r) (R.r ∘ Q.l) N u) (u0 : u ≠ 0) (con : ∀ q, algebraMap E.κ R (R.r (parameters₂ Q q)) = parameters₂ Q q) (ne : x.f (hk₁ t) ≠ 0) :
    z (a * b') = z (a' * b) := by
  have et : ((Q.toLoc.map R.r).map (algebraMap E.κ R)).t = Q.t := funext fun j => con (.inl j)
  have el : algebraMap E.κ R ∘ R.r ∘ Q.l = Q.l := funext fun j => con (.inr j)
  obtain ⟨-, sq, -, ca⟩ := sw.map (algebraMap E.κ R)
  rw [et, el] at sq ca
  obtain ⟨B, i, y, hy, e, el, ev⟩ := hx.exists_line ok sm eQ sq fun v g => by
    rw [Pl.mul, map_scaledMul, map_scaledMul, show ((N v).map (algebraMap E.κ R)).map R.r.toRingHom = N v from Matrix.ext fun _ _ => R.r.commutes _]; exact sw.comm v g
  have val {π a b} (c : E.κ) (h : IsFn S d π (RingHom.ker z) P s t a b) (δ : ∀ v g i, R.r (Q.δ v g (π i)) = R.r (Q.δ v g i))
      (ca : ∀ (v : WildPrime D.K) (g i k), Out (up v.1) i k ∨ i = k → conj d Q.t Q.l (algebraMap E.κ R c • (N v).map (algebraMap E.κ R)) (Q.c v g).y (π i) (π k) = (Q.c v g).y i k) :
      Val (i.toRingHom.comp (y.f.comp hk₁).toRingHom) P s t c (algebraMap _ _ (z a) / algebraMap _ _ (z b)) := fun R' φ r =>
    have k (a : R) : R'.r (φ.toRingHom.comp C a) = R.r a := Lat.r_map (φ.comp CAlgHom) a
    (hy.map (φ.comp i)).value ok h (f := φ.toRingHom.comp C) (μ := φ.toRingHom X) (N := fun v => (N v).map (algebraMap E.κ R)) fl
      (by rw [← line_map]; exact congrArg (Loc.map φ) e) (congrArg (φ ∘ ·) el :) sq (by rw [k, R.r.commutes]; exact r.symm) (by simpa only [k] using δ) ca
  have := (val 0 h (fun _ _ _ => rfl) (by simp [conj_zero ok])).eq (B.r.toRingHom.comp (y.f.comp hk₁).toRingHom)
    (val u⁻¹ h' (sw.δ ok (inv_mul_cancel₀ u0)) fun v g => ca (.id _) _ (by rw [RingHom.id_apply, ← map_mul, inv_mul_cancel₀ u0, map_one]) v (Q.c v g).y (fl.tri v g))
    h.monic (fun _ => map_r i _) fun z => ne ((ev _).symm.trans ((congrArg _ z).trans eval_zero))
  rw [div_eq_div_iff (by simpa using h.ne) (by simpa using h'.ne)] at this
  exact FaithfulSMul.algebraMap_injective E.Λ E.κ (by simpa only [map_mul] using this)

end ArtinAllFields.EF.LocalAtP.TripodSolutions.LineJets
