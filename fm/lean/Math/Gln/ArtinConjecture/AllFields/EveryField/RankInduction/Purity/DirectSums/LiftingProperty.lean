import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
open ArtinSoluble.CA IsLocalRing Function Smo Ideal.Quotient
variable {O ρ σ τ L P B U V : Type} [CommRing O] [IsCNL O] [CommRing L] [Algebra O L] [CommRing P] [Algebra O P] [CommRing B] [Algebra O B]
  [CommRing U] [Algebra O U] [CommRing V]

variable (O B) in
class Res : Prop where
  loc : IsLocalHom (algebraMap O B)
  res : ∀ b : B, ∃ c, ¬ IsUnit (b - algebraMap O B c)
scoped instance anal_of_res [IsCNL B] [h : Res O B] : AnalyticLocalRing O B := have := h.loc; inferInstance
scoped instance (priority := 900) res_local [h : Res O B] [IsCNL B] (f : Ser O σ →ₐ[O] B) : IsLocalHom f := Ser.isLocalHom_of_res f h.res

theorem unit_iff [IsLocalRing B] [IsLocalRing U] {f : B →ₐ[O] U} (s : Surjective f) {b} : IsUnit (f b) ↔ IsUnit b :=
  ⟨(IsLocalHom.of_surjective f.toRingHom s).1 b, .map f⟩
scoped instance res_quot {I : Ideal (Ser O σ)} [IsCNL (Ser O σ ⧸ I)] : Res O (Ser O σ ⧸ I) :=
  have u := fun b => (unit_iff (b := b) (mkₐ_surjective O I)).1
  ⟨⟨fun a h => (AnalyticLocalRing.loc (B := Ser O σ)).1 a (u (algebraMap O _ a) h)⟩, mk_surjective.forall.2 fun r => ⟨Ser.const O r, fun h => Ser.sub_const_mem_max r (u _ h)⟩⟩

theorem le_ker_mk {I J : Ideal L} (l : I ≤ J) : I ≤ RingHom.ker (mkₐ O J) := fun _ m => eq_zero_iff_mem.2 (l m)
theorem ker_comp {I : Ideal L} {f : L →ₐ[O] B} (l : I ≤ RingHom.ker f) (g : B →ₐ[O] U) : I ≤ RingHom.ker (g.comp f) :=
  fun _ m => (congrArg g (l m)).trans (map_zero g)

variable (O) in
structure Ext (φ : U →+* V) where
  B : Type
  [ring : CommRing B] [alg : Algebra O B] [cnl : IsCNL B]
  ε : B →ₐ[O] U
  ι : V →+ B
  onto : Surjective φ
  sur : Surjective ε
  inj : Injective ι
  ker : ∀ b, ε b = 0 ↔ ∃ m, ι m = b
  mul : ∀ b m, b * ι m = ι (φ (ε b) * m)
attribute [instance] Ext.ring Ext.alg Ext.cnl

variable {φ : U →+* V}

open TrivSqZeroExt in
theorem exists_ext [IsCNL P] [IsLocalRing U] (sφ : Surjective φ) (π : P →ₐ[O] U) (sπ : Surjective π) {l} (h : Fn (φ.comp π.toRingHom) (RingHom.ker π.toRingHom) l) :
    ∃ (E : Ext O φ) (θ : P →ₐ[O] E.B), (∀ x, E.ε (θ x) = π x) ∧ ∀ x, π x = 0 → θ x = E.ι (l x) := by
  have l0 : l 0 = 0 := h.ker.zero_mem.2
  let J : Ideal (DualNumber P) :=
    { carrier := {x | π x.fst = 0 ∧ l x.fst + φ (π x.snd) = 0}
      zero_mem' := by simp [l0]
      add_mem' := fun a b => ⟨by simp [a.1, b.1], by simp only [fst_add, snd_add, map_add, h.add _ a.1 _ b.1]; linear_combination a.2 + b.2⟩
      smul_mem' := fun c x a => ⟨by simp [a.1], by simp [h.mul _ _ a.1, a.1, ← mul_add, a.2]⟩ }
  obtain ⟨B, _, _, _, q, ε, sq, hε, eq⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra O B) (_ : IsCNL B) (q : DualNumber P →ₐ[O] B) (ε : B →ₐ[O] U),
      Surjective q ∧ (∀ x, ε (q x) = π x.fst) ∧ ∀ x y : DualNumber P, q x = q y ↔ π (x - y).fst = 0 ∧ l (x - y).fst + φ (π (x - y).snd) = 0 := by
    let ε := liftₐ J (π.comp (fstHom O P P)) fun _ a => a.1
    have : IsLocalRing (DualNumber P) := .of_isUnit_or_isUnit_one_sub_self fun a => by
      simpa [isUnit_iff_isUnit_fst] using isUnit_or_isUnit_one_sub_self a.fst
    have := ε.toRingHom.domain_nontrivial
    have := IsLocalRing.of_surjective' (Ideal.Quotient.mk J) mk_surjective
    have : Module.Finite P (DualNumber P) := inferInstanceAs (Module.Finite P (P × P))
    exact ⟨_ ⧸ J, inferInstance, inferInstance, isCNL_of_finite_of_isLocalRing (algebraMap P _) (RingHom.finite_algebraMap.2 inferInstance), mkₐ O J, ε, mk_surjective,
      fun _ => rfl, fun _ _ => Ideal.Quotient.eq⟩
  obtain ⟨s, hs⟩ : ∃ s : V → P, ∀ m, φ (π (s m)) = m := (sφ.comp sπ).hasRightInverse
  let ι : V →+ B := .mk' (fun m => q (inr (s m))) fun a b => by rw [← map_add, eq]; simp [hs, l0]
  have hι (m) : ι m = q (inr (s m)) := rfl
  refine ⟨⟨B, ε, ι, sφ, sπ.forall.2 fun x => ⟨q (inl x), hε _⟩, fun a b e => ?_, sq.forall.2 fun x => ⟨fun z => ⟨l x.fst + φ (π x.snd), .symm ?_⟩, fun ⟨m, e⟩ => ?_⟩,
    sq.forall.2 fun x m => ?_⟩, q.comp (inlAlgHom O P P), fun _ => hε _, fun x z => (eq (inl x) _).2 (by simp [z, hs])⟩
  · rw [hι, hι, eq] at e; simpa [hs, l0, sub_eq_zero] using e
  · rw [hε] at z; rw [hι, eq]; simp [z, hs]
  · rw [← e, hι, hε]; simp
  · rw [hι, hι, ← map_mul, eq]; simp [hs, hε, l0]; ring

namespace Ext
variable (E : Ext O φ)

instance [IsLocalRing U] [h : Res O U] : Res O E.B :=
  ⟨⟨fun a u => h.loc.1 a (E.ε.commutes a ▸ u.map E.ε)⟩, fun b => (h.res (E.ε b)).imp fun _ n u => n (by simpa using u.map E.ε)⟩

@[simp] theorem ε_ι (m) : E.ε (E.ι m) = 0 := (E.ker _).2 ⟨m, rfl⟩

structure Hom (E' : Ext O φ) (θ : E.B →ₐ[O] E'.B) (u : V) : Prop where
  ε : ∀ b, E'.ε (θ b) = E.ε b
  ι : ∀ m, θ (E.ι m) = E'.ι (u * m)

theorem Hom.comp {E E' E'' : Ext O φ} {θ θ' u u'} (h : E.Hom E' θ u) (k : E'.Hom E'' θ' u') : E.Hom E'' (θ'.comp θ) (u' * u) :=
  ⟨fun _ => (k.ε _).trans (h.ε _), fun m => by simp [h.ι, k.ι, mul_assoc]⟩
theorem Hom.over {E E' : Ext O φ} {θ u} (h : E.Hom E' θ u) {g : L →ₐ[O] E.B} {f} (e : E.ε.comp g = f) : E'.ε.comp (θ.comp g) = f :=
  AlgHom.ext fun x => (h.ε (g x)).trans (AlgHom.congr_fun e x)

theorem scale [IsLocalRing U] (u : V) : ∃ E' θ, E.Hom E' θ u := by
  obtain ⟨l, hl⟩ : ∃ l : E.B → V, ∀ m, l (E.ι m) = m := E.inj.hasLeftInverse
  obtain ⟨E', θ, a, b⟩ := exists_ext E.onto E.ε E.sur (Fn.smul (l := l) ⟨fun x a y b => by
    obtain ⟨x, rfl⟩ := (E.ker x).1 a; obtain ⟨y, rfl⟩ := (E.ker y).1 b; simp only [← map_add, hl],
    fun x y b => by obtain ⟨y, rfl⟩ := (E.ker y).1 b; rw [E.mul, hl, hl]; rfl, fun _ a => (congrArg φ a).trans φ.map_zero⟩ u)
  exact ⟨E', θ, a, fun m => by rw [b _ (E.ε_ι m), hl]⟩

theorem add_der (g : P →ₐ[O] E.B) {ψ : P →+* V} {d} (h : Der ψ d) (e : ∀ x, φ (E.ε (g x)) = ψ x) (o : ∀ a, d (algebraMap O P a) = 0) :
    ∃ g' : P →ₐ[O] E.B, ∀ x, g' x = g x + E.ι (d x) :=
  ⟨{ toFun x := g x + E.ι (d x)
     map_one' := by simp [show d 1 = 0 by simpa using o 1]
     map_zero' := by simp [show d 0 = 0 by simpa using o 0]
     commutes' a := by simp [o]
     map_add' x y := by simp only [h.add, map_add]; ring
     map_mul' x y := by
      have : E.ι (d x) * E.ι (d y) = 0 := by simp [E.mul]
      simp only [h.mul, ← e, map_add, ← E.mul, map_mul]; linear_combination -this }, fun _ => rfl⟩

theorem sub_der (g g' : P →ₐ[O] E.B) {ψ : P →+* V} (e : ∀ x, φ (E.ε (g x)) = ψ x) (h : ∀ x, E.ε (g' x) = E.ε (g x)) :
    ∃ d, Der ψ d ∧ ∀ x m, d x = m ↔ g' x = g x + E.ι m := by
  choose d hd using fun x => (E.ker (g' x - g x)).1 (by simp [h])
  refine ⟨d, ⟨fun x y => E.inj ?_, fun x y => E.inj ?_⟩, fun x m => by rw [← E.inj.eq_iff, hd, sub_eq_iff_eq_add']⟩
  · simp only [map_add, hd]; ring
  · rw [← e, ← e, ← h x]; simp only [map_add, ← E.mul, hd, map_mul]; ring

variable {f : L →ₐ[O] Ser O τ} {𝔠 : Ideal L} {I 𝔭 : Ideal (Ser O τ)}

theorem lift [IsCNL U] [Res O U] (h : SmoothAt f 𝔠 I 𝔭) (x : Ser O τ →ₐ[O] U) (kx : I ≤ RingHom.ker x) (g : L →ₐ[O] E.B) (kg : 𝔠 ≤ RingHom.ker g)
    (c : E.ε.comp g = x.comp f) : ∃ u ∉ 𝔭, ∃ E' θ, E.Hom E' θ (φ (x u)) ∧ ∃ y : Ser O τ →ₐ[O] E'.B, I ≤ RingHom.ker y ∧ E'.ε.comp y = x ∧ y.comp f = θ.comp g := by
  have key {A W : Type} [CommRing A] [Algebra O A] [IsCNL A] [CommRing W] [Algebra O W] [IsCNL W] (f : A →ₐ[O] W) {𝔭} [Ideal.IsPrime 𝔭] (h : Jacobian f.toRingHom 𝔭)
      (x : W →ₐ[O] U) (lx : ∀ r, IsUnit (x r) → IsUnit r) (g : A →ₐ[O] E.B) (c : ∀ a, E.ε (g a) = x (f a)) :
      ∃ u ∉ 𝔭, ∃ E' θ, E.Hom E' θ (φ (x u)) ∧ ∃ y : W →ₐ[O] E'.B, (∀ r, E'.ε (y r) = x r) ∧ ∀ a, y (f a) = θ (g a) := by
    obtain ⟨n, π, δ, u, sπ, πc, hu, mem, sq⟩ := Smo.split h
    obtain ⟨E', θ, H⟩ := E.scale (φ (x (π u)))
    choose z hz using fun i => E.sur (x (π (.X i)))
    have nu (i) : ¬ IsUnit (x (π (.X i))) := mt (lx _) (Smo.X_mem sπ i)
    obtain ⟨m, mc, mx⟩ := Smo.ev g.toRingHom (maximalIdeal _) z fun i a => nu i (hz i ▸ IsUnit.map E.ε a)
    have e (r) : E.ε (m r) = x (π r) := (ps_ext (x.toRingHom.comp π) (E.ε.toRingHom.comp m) nu (by simp [mc, πc, c]) (by simp [mx, hz]) r).symm
    have k (r) (z : π r = 0) := (E.ker (m r)).1 (by rw [e, z, map_zero])
    choose d hd using fun r => k _ (mem r)
    have D : Der (φ.comp (E.ε.toRingHom.comp m)) fun r => -d r :=
      ⟨fun a b => E.inj (by simp [hd, add_comm]), fun a b => E.inj (by simp [← E.mul, hd, add_comm])⟩
    have dc (a) : d (.C a) = 0 := E.inj (by rw [hd, show δ (.C a) = 0 from δ.map_algebraMap a, map_zero, map_zero])
    obtain ⟨y, hy⟩ := E'.add_der (θ.comp ⟨m, fun a => (congrArg m MvPowerSeries.algebraMap_apply).trans ((mc _).trans (g.commutes a))⟩) D
      (fun _ => congrArg φ (H.ε _)) fun a => by simp [MvPowerSeries.algebraMap_apply, dc]
    replace hy (r) : y r = θ (m r) + E'.ι (-d r) := hy r
    have z2 : RingHom.ker π * RingHom.ker π ≤ RingHom.ker m := Ideal.mul_le.2 fun a ha b hb => by
      obtain ⟨_, a⟩ := k a ha; obtain ⟨_, b⟩ := k b hb; simp [← a, ← b, E.mul]
    obtain ⟨w, hw⟩ : ∃ w : W →+* E'.B, ∀ r, w (π r) = y r := ⟨_, π.liftOfSurjective_comp_apply sπ ⟨y.toRingHom, fun r z => by
      obtain ⟨v, a⟩ := k r z
      have : d r = φ (x (π u)) * v := E.inj (by rw [hd, ← e, ← E.mul, a]; simpa [sub_eq_zero] using z2 (sq r z))
      simp [hy, ← a, H.ι, this]⟩⟩
    have wf (a) : w (f a) = θ (g a) := (congrArg w (πc a).symm).trans (by simp [hw, hy, dc, mc])
    exact ⟨_, hu, E', θ, H, ⟨w, fun a => by simpa using wf (algebraMap O A a)⟩, sπ.forall.2 fun r => by simp [hw, hy, H.ε, e], wf⟩
  have := h.cnl; have := h.isCompleteNoetherianLocal_quotient₄; have := h.prime_map
  obtain ⟨u, hu, E', θ, H, y, a, b⟩ := key (Ideal.quotientMapₐ I f h.le) h.jac (liftₐ I x kx) (mk_surjective.forall.2 fun r u => (IsUnit.of_map x r u).map _)
    (liftₐ 𝔠 g kg) (mk_surjective.forall.2 fun a => AlgHom.congr_fun c a)
  obtain ⟨u, rfl⟩ := mk_surjective u
  exact ⟨u, mt (Ideal.mem_map_of_mem _) hu, E', θ, H, y.comp (mkₐ O I), ker_comp (le_ker_mk le_rfl) _, AlgHom.ext fun _ => a _,
    AlgHom.ext fun r => b (Ideal.Quotient.mk _ r)⟩
end Ext

theorem smooth_of_lift {f : L →ₐ[O] Ser O τ} {𝔠 : Ideal L} {I 𝔭 : Ideal (Ser O τ)} (_ : IsCNL (L ⧸ 𝔠)) (_ : IsCNL (Ser O τ ⧸ I)) (q : 𝔭.IsPrime) (m : I ≤ 𝔭) (l : 𝔠 ≤ I.comap f)
    (H : ∀ {U V : Type} [CommRing U] [Algebra O U] [IsCNL U] [Res O U] [CommRing V] [IsDomain V] {φ : U →+* V} (E : Ext O φ) (x : Ser O τ →ₐ[O] U) (g : L →ₐ[O] E.B),
      (∀ r ∉ 𝔭, φ (x r) ≠ 0) → I ≤ RingHom.ker x → 𝔠 ≤ RingHom.ker g → E.ε.comp g = x.comp f →
        ∃ u ≠ 0, ∃ E' θ, E.Hom E' θ u ∧ ∃ y : Ser O τ →ₐ[O] E'.B, I ≤ RingHom.ker y ∧ E'.ε.comp y = x ∧ y.comp f = θ.comp g) : SmoothAt f 𝔠 I 𝔭 := by
  obtain ⟨n, π, s, hc⟩ := pres l
  refine of_pres q m l π s hc fun t ht => ?_
  let j : L →ₐ[O] PS n (L ⧸ 𝔠) := ⟨MvPowerSeries.C.comp (Ideal.Quotient.mk 𝔠), fun _ => by rw [MvPowerSeries.algebraMap_apply]; rfl⟩
  obtain ⟨E, g, a, b⟩ := exists_ext (O := O) (factor_surjective m) ⟨π, fun a => (congrArg π (j.commutes a).symm).trans ((hc _).trans (congrArg _ (f.commutes a)))⟩ s ht
  obtain ⟨u, hu, E', θ, h, y, k, e, c⟩ := H E (mkₐ O I) (g.comp j) (fun r n z => n (eq_zero_iff_mem.1 z)) (le_ker_mk le_rfl)
    (ker_comp (I := 𝔠) (f := j) (fun r z => (congrArg MvPowerSeries.C (eq_zero_iff_mem.2 z)).trans (map_zero _)) g) (AlgHom.ext fun r => (a _).trans (hc r))
  have sec : ∀ r, E'.ε (liftₐ I y k r) = r := mk_surjective.forall.2 fun r => AlgHom.congr_fun e r
  obtain ⟨d, D, hd⟩ := E'.sub_der ((liftₐ I y k).comp (E.ε.comp g)) (θ.comp g) (ψ := (factor m).comp π) (fun r => congrArg _ ((sec _).trans (a r)))
    fun r => (h.ε _).trans (sec _).symm
  replace a (r) : E.ε (g r) = π r := a r
  simp only [AlgHom.comp_apply, a] at hd
  refine ⟨u, hu, d, D, mk_surjective.forall.2 fun r => ?_, fun r z => ?_⟩
  · rw [hd, hc, map_zero, add_zero]; exact (AlgHom.congr_fun c r).symm
  · rw [hd, z, map_zero, zero_add, b r z, h.ι]

def rng (q : L →ₐ[O] B) (I : Ideal B) : Subalgebra O B := ((mkₐ O I).comp q).range.comap (mkₐ O I)
theorem mem_rng {q : L →ₐ[O] B} {I r} : r ∈ rng q I ↔ ∃ x, q x - r ∈ I := exists_congr fun _ => Ideal.Quotient.eq

theorem exists_factor [IsLocalRing B] [AnalyticLocalRing O B] {q : Ser O ρ →ₐ[O] B} {I} (ne : I ≠ ⊤) (f : Ser O σ →ₐ[O] B) [IsLocalHom f] (h : ∀ a, f (Ser.X O a) ∈ rng q I) :
    ∃ g : Ser O σ →ₐ[O] Ser O ρ, ∀ r, q (g r) - f r ∈ I := by
  choose z e using fun a => mem_rng.1 (h a)
  have m (a) : z a ∈ maximalIdeal _ := fun u =>
    (Submodule.sub_mem_iff_left _ ((Ser.isLocalHom_iff f).1 ‹_› a)).1 (le_maximalIdeal ne (e a)) (u.map q)
  exact ⟨Ser.ev O z, fun r => sub_mem_comm_iff.1 (Ser.sub_mem f (q.comp (Ser.ev O z)) (fun a => by rw [AlgHom.comp_apply, Ser.ev_X m]; exact sub_mem_comm_iff.1 (e a)) r)⟩

open SerAux Filter
variable {I : Ideal (Ser O τ)}
variable (I) in
abbrev subvariableSeries (s : Finset τ) := rng ((inc O s).comp (res O s)) I

theorem eventually_mem_few (r) : ∀ᶠ s in atTop, r ∈ subvariableSeries I s := (inc_res r).mono fun _ e => mem_rng.2 ⟨r, by simp [e]⟩

theorem eventually_forall_map_mem_few (ne : I ≠ ⊤) {g : Ser O σ →ₐ[O] Ser O τ} {J} (l : J ≤ I.comap g) (_ : IsNoetherianRing (Ser O σ ⧸ J)) : ∀ᶠ s in atTop, ∀ r, g r ∈ subvariableSeries I s := by
  have := Ser.isCompleteNoetherianLocal_series_quotient (ne_top_of_le_ne_top (Ideal.comap_ne_top g ne) l)
  obtain ⟨n, π, su, c⟩ := exists_pres (algebraMap O (Ser O σ ⧸ J)) Res.res
  obtain ⟨e, -⟩ := Ser.exists_equiv (O := O) (σ := Fin n)
  obtain ⟨k, hk⟩ := exists_factor (q := mkₐ O J) bot_ne_top (AlgHom.comp ⟨π, c⟩ e.toAlgHom) fun _ => mem_rng.2 ((mk_surjective _).imp fun _ => sub_eq_zero.2)
  filter_upwards [eventually_all.2 fun i => eventually_mem_few (I := I) (g (k (Ser.X O i)))] with s h r
  obtain ⟨w, hw⟩ := exists_factor ne (g.comp k) h
  obtain ⟨x, hx⟩ := su.comp e.surjective (mkₐ O J r)
  have : k x - r ∈ J := Ideal.Quotient.eq.1 ((sub_eq_zero.1 (hk x)).trans hx)
  exact mem_rng.2 ⟨w x, by simpa using I.add_mem (hw x) (Ideal.mem_comap.1 (l this))⟩

theorem isNoetherianRing_quotient_of_mem_few (ne : I ≠ ⊤) {s} (h : ∀ a, Ser.X O a ∈ subvariableSeries I s) : IsNoetherianRing (Ser O τ ⧸ I) := by
  obtain ⟨w, hw⟩ := exists_factor ne (.id O _) h
  exact isNoetherianRing_of_surjective _ _ ((mkₐ O I).comp (inc O s)).toRingHom (mk_surjective.forall.2 fun r => ⟨res O s (w r), Ideal.Quotient.eq.2 (hw r)⟩)

end ArtinAllFields.EF.RankInduction₂.Purity₃.DirectSums
