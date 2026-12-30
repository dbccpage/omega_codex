import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.CharacterFamilies.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.Gal.CharacterFamilies
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {z : Point (Y n b S)}

theorem exists_wild (F : Fld E) : ∃ u : F.Prime, Wild u := by
  obtain ⟨w, hw⟩ := ArtinSoluble.Selmer.pPlaces_nonempty (p := p)
  refine ⟨F.prime w, ?_⟩
  show (F.prime w).place ∈ pPlaces p
  rw [← F.mover_smul]
  exact ((wildLev F).isLevel.stable.smul_mem_iff (F.mover_mem w)).2 hw

theorem prod_χ_mul (h0 : I0 n b S ≤ z.ker) (i : Fin (n + 1)) (g h : F.G) : z.pt.χ i (g * h) = z.pt.χ i g * z.pt.χ i h := by
  have e : ∀ x, z.pt.χ i x = Ideal.Quotient.lift (I0 n b S) z.f (fun a ha => h0 ha) ((Y0.chars n b S i x : Y0 n b S)) := fun x => by
    rw [Y0.coe_chars]; rfl
  rw [e, e, e, map_mul, Units.val_mul, map_mul]

theorem χ_one (i : Fin (n + 1)) : z.pt.χ i 1 = 1 := by
  show z.f (((upt n b S).x 1).y i i) = 1
  rw [(isLocPt_universalPoint n b S).one]
  show z.f ((1 : Mat n (Y n b S)) i i) = 1
  simp

def diagCharProd (h0 : I0 n b S ≤ z.ker) (J : Finset (Fin (n + 1))) : F.G →* z.k where
  toFun g := ∏ i ∈ J, z.pt.χ i g
  map_one' := Finset.prod_eq_one fun i _ => χ_one i
  map_mul' g h := by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => prod_χ_mul h0 i g h

@[simp] theorem diagCharProd_apply (h0 : I0 n b S ≤ z.ker) (J : Finset (Fin (n + 1))) (g : F.G) :
    diagCharProd h0 J g = ∏ i ∈ J, z.pt.χ i g := rfl

theorem χ_unr {i : Fin (n + 1)} {g : F.G} (h : g ∈ inertiaOff F.G S.set) : z.pt.χ i g = 1 := by
  show z.f (((upt n b S).x g).y i i) = 1
  rw [(isLocPt_universalPoint n b S).unr g h]
  show z.f ((1 : Mat n (Y n b S)) i i) = 1
  simp

theorem prod_χ_unr (J : Finset (Fin (n + 1))) {g : F.G} (h : g ∈ inertiaOff F.G S.set) : ∏ i ∈ J, z.pt.χ i g = 1 :=
  Finset.prod_eq_one fun _ _ => χ_unr h

theorem isCont_diagCharProd (h0 : I0 n b S ≤ z.ker) (J : Finset (Fin (n + 1))) : IsCont (Y n b S) fun g => diagCharProd h0 J g := by
  refine IsCont.prod J fun i _ => ?_
  exact ((isLocPt_universalPoint n b S).cont_y i i).map (Algebra.linearMap (Y n b S) z.k)

theorem isCont_one : IsCont (Y n b S) fun g => (1 : F.G →* z.k) g := IsCont.const (1 : z.k)

theorem clKer_le_eqLocus_diagCharProd (h0 : I0 n b S ≤ z.ker) (hS : S.IsDeep) (J : Finset (Fin (n + 1))) : clKer F.G S.set ≤ (diagCharProd h0 J).eqLocus 1 := by
  intro g hg
  show ∏ i ∈ J, z.pt.χ i g = 1
  refine Finset.prod_eq_one fun i _ => ?_
  have hl : IsLocalHom (Ideal.Quotient.mk (I0 n b S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  have P := (isLocPt_universalPoint n b S).map (Ideal.Quotient.mk (I0 n b S))
  have e := (P.toTorus_sum (O := ℤ_[p]) hS (padicIntHom p (Y0 n b S)) (Y0.t_eq n b S) (Y0.chars n b S)
    (fun i x => Y0.coe_chars n b S i x)).1 i g hg
  have v : z.pt.χ i g = Ideal.Quotient.lift (I0 n b S) z.f (fun a ha => h0 ha) ((Y0.chars n b S i g : Y0 n b S)) := by
    rw [Y0.coe_chars]; rfl
  rw [v, e, Units.val_one, map_one]

theorem isClosed_eqLocus {f f' : F.G →* z.k} (a : IsCont (Y n b S) fun g => f g) (a' : IsCont (Y n b S) fun g => f' g) :
    IsClosed ((f.eqLocus f' : Subgroup F.G) : Set F.G) := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro x hx
  obtain ⟨N, fg, mem, c⟩ := a.sub a'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, f x - f' x ∉ Ring.jacobson (Y n b S) ^ m • N := by
    by_contra ne
    simp only [not_exists, not_not] at ne
    exact hx (sub_eq_zero.1 (IsCont.krull fg ne))
  filter_upwards [c m x] with y hy e
  refine hm ?_
  have e' : f y - f' y = 0 := sub_eq_zero.2 e
  rw [e', zero_sub, Submodule.neg_mem_iff] at hy
  exact hy

theorem clKer_le_eqLocus {f f' : F.G →* z.k} (a : clKer F.G S.set ≤ f.eqLocus 1) (a' : clKer F.G S.set ≤ f'.eqLocus 1) :
    clKer F.G S.set ≤ f.eqLocus f' := fun g hg => (a hg).trans (a' hg).symm

theorem char_zero (h0 : I0 n b S ≤ z.ker) : (p : z.k) = 0 := by simpa using h0 p_mem_I0

theorem eq_of_pow_eq (h0 : I0 n b S ≤ z.ker) {f f' : F.G →* z.k} (a : IsCont (Y n b S) fun g => f g)
    (a' : IsCont (Y n b S) fun g => f' g) (k : clKer F.G S.set ≤ f.eqLocus 1) (k' : clKer F.G S.set ≤ f'.eqLocus 1)
    {m : ℕ} (hm : 0 < m) {g : F.G} (h : f (g ^ m) = f' (g ^ m)) : f g = f' g := by
  have : CharP z.k p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (char_zero h0)
  obtain ⟨j, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p (Fact.out : p.Prime).ne_one
  have h' : f (g ^ r) = f' (g ^ r) := by
    refine iterateFrobenius_inj z.k p j ?_
    simpa [iterateFrobenius_def, ← map_pow, ← pow_mul, mul_comm] using h
  show g ∈ f.eqLocus f'
  refine mem_of_open (isClosed_eqLocus a a') (clKer_le_eqLocus k k') fun U _ le _ ⟨N, hN⟩ => ?_
  have co : (r : ℤ).gcd ((p : ℤ) ^ N) = 1 := by
    rw [← Nat.cast_pow, Int.gcd_natCast_natCast]
    exact Nat.Coprime.pow_right N (((Fact.out : p.Prime).coprime_iff_not_dvd.2 hr).symm)
  have bez := Int.gcd_eq_gcd_ab (r : ℤ) ((p : ℤ) ^ N)
  rw [co, Nat.cast_one] at bez
  have : g = (g ^ r) ^ (Int.gcdA r ((p : ℤ) ^ N)) * (g ^ p ^ N) ^ (Int.gcdB r ((p : ℤ) ^ N)) := by
    rw [← zpow_natCast g r, ← zpow_natCast g (p ^ N), ← zpow_mul, ← zpow_mul, ← zpow_add, Nat.cast_pow, ← bez, zpow_one]
  rw [this]
  exact mul_mem (zpow_mem (le h') _) (zpow_mem (hN g) _)

theorem exists_ne {κ : Type} (s : Finset κ) (h0 : I0 n b S ≤ z.ker) {f : F.G →* z.k} {f' : κ → F.G →* z.k}
    (a : IsCont (Y n b S) fun g => f g) (a' : ∀ j ∈ s, IsCont (Y n b S) fun g => f' j g)
    (k : clKer F.G S.set ≤ f.eqLocus 1) (k' : ∀ j ∈ s, clKer F.G S.set ≤ (f' j).eqLocus 1)
    (ne : ∀ j ∈ s, ∃ g, F.ε g = 1 ∧ f g ≠ f' j g) : ∃ g, F.ε g = 1 ∧ ∀ j ∈ s, f g ≠ f' j g := by
  by_contra con
  simp only [not_exists, not_and, not_forall, not_not] at con
  let G0 : Subgroup F.G :=
    { carrier := {g | F.ε g = 1}
      one_mem' := map_one F.ε
      mul_mem' := fun {x y} hx hy => by show F.ε (x * y) = 1; rw [map_mul, show F.ε x = 1 from hx, show F.ε y = 1 from hy, one_mul]
      inv_mem' := fun {x} hx => by show F.ε x⁻¹ = 1; rw [map_inv, show F.ε x = 1 from hx, inv_one] }
  let H : κ → Subgroup G0 := fun j => (f.eqLocus (f' j)).comap G0.subtype
  obtain ⟨j, hj, fi⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (H := H) (g := fun _ => 1) (s := s) (by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨j, hj, e⟩ := con x.1 x.2
    exact Set.mem_iUnion₂.2 ⟨j, hj, x, e, one_mul x⟩)
  obtain ⟨g, hg, d⟩ := ne j hj
  obtain ⟨m, hm, -, e⟩ := Subgroup.exists_pow_mem_of_index_ne_zero fi.index_ne_zero (⟨g, hg⟩ : G0)
  exact d (eq_of_pow_eq h0 a (a' j hj) k (k' j hj) hm e)

theorem isCont_lower (l : S ≤ T) {f : F.G → z.k} (a : @IsCont (Y n b T) _ F.G z.k _ _ (z.f.comp (lower n b l)).toAlgebra.toModule f) :
    IsCont (Y n b S) f := by
  let _ := (z.f.comp (lower n b l)).toAlgebra
  obtain ⟨N, fg, mem, c⟩ := a
  obtain ⟨s, hs⟩ := fg
  refine ⟨Submodule.span (Y n b S) (N : Set z.k), ?_, fun t => Submodule.subset_span (mem t), fun m t => (c m t).mono fun t' h => ?_⟩
  · refine ⟨s, le_antisymm (Submodule.span_mono (hs ▸ Submodule.subset_span)) (Submodule.span_le.2 fun x hx => ?_)⟩
    rw [SetLike.mem_coe, ← hs] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul r x _ a => exact Submodule.smul_mem _ (lower n b l r) a
  · generalize f t' - f t = u at h ⊢
    refine Submodule.smul_induction_on h (fun r hr x hx => ?_) fun x y a b => add_mem a b
    have : lower n b l r ∈ Ring.jacobson (Y n b S) ^ m := by
      refine (Ideal.map_le_iff_le_comap.1 ?_) hr
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 (IsCont.jacobson_le _)) m
    exact Submodule.smul_mem_smul this (Submodule.subset_span hx)

theorem at_χ (l : S ≤ T) (i : Fin (n + 1)) (g : F.G) : ((z.at l).pt.χ i g : z.k) = z.pt.χ i g := by
  show z.f (lower n b l ((upt n b T).χ i g)) = z.f ((upt n b S).χ i g)
  rw [← universalPoint_map_lower n b l]; rfl

theorem at_δ (l : S ≤ T) (v : F.Prime) (i : Fin (n + 1)) (g : F.G) : ((z.at l).pt.δ v i g : z.k) = z.pt.δ v i g := by
  show ((upt n b T).map (z.f.comp (lower n b l))).δ v i g = ((upt n b S).map z.f).δ v i g
  rw [← universalPoint_map_lower n b l, GPt.δ_map, GPt.δ_map, GPt.δ_map]; rfl

theorem restrict (h0 : I0 n b S ≤ z.ker) (ok : Ok n b S) (l : S ≤ T) (hT : T.IsDeep) {I : T.primes → Finset (Fin (n + 1))}
    (hI : (z.at l).Contributes I) :
    z.Contributes (fun v : S.primes => I ⟨v.1, primes_subset.2 l v.2⟩) ∧ ∃ ω : F.G →* z.k,
      (IsCont (Y n b S) fun g => ω g) ∧ clKer F.G S.set ≤ ω.eqLocus 1 ∧
      ∀ (v : T.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, z.pt.χ i g := by
  obtain ⟨fam, ω0, has, cont, loc⟩ := (contributes_iff ((I0_le_at l).2 h0) (ok.mono l hT)).1 hI
  let ω : F.G →* z.k := ω0
  have c : IsCont (Y n b S) fun g => ω g := isCont_lower l cont
  have cl := isClosed_eqLocus c isCont_one
  have loc' : ∀ (v : T.primes), ∀ g ∈ Dec v.1, ω g = ∏ i ∈ I v, z.pt.χ i g := fun v g hg =>
    (loc v g hg).trans (Finset.prod_congr rfl fun i _ => at_χ l i g)
  have kT : clKer F.G T.set ≤ ω.eqLocus 1 := fun g hg => by
    show ω g = 1
    exact congrArg Units.val (has g hg)
  have kS : clKer F.G S.set ≤ ω.eqLocus 1 := clKer_le cl kT fun v hv hv' x hx => by
    show ω x = 1
    rw [loc' ⟨v, hv⟩ x (Place.I_le_D _ hx)]
    exact prod_χ_unr _ ⟨v.place, mt S.mem_primes.2 hv', hx⟩
  refine ⟨(contributes_iff h0 ok).2 ⟨?_, ω, fun g hg => Units.ext (kS hg), c, fun v => loc' ⟨v.1, primes_subset.2 l v.2⟩⟩,
    ω, c, kS, loc'⟩
  obtain ⟨r, r0, rN, hr⟩ := fam
  exact ⟨r, r0, rN, fun v => hr _⟩

theorem exists_eq_smul_sigma_of_vanish_on_deep (ok : Ok n b S) :
    ∀ η ∈ S.homs (ZMod p), (∀ w ∈ {w | w ∈ S.primes ∧ Deep w}, ∀ x ∈ Dec w, η x = 0) → ∃ c : ZMod p, η = c • F.σ := by
  intro η hη h
  refine ok.l1 η hη fun w hw d g hg => ?_
  have st : (F.prime w).place ∈ S := by
    rw [← F.mover_smul]; exact (S.isLevel.stable.smul_mem_iff (F.mover_mem w)).2 hw
  let m : F.G := ⟨_, F.mover_mem w⟩
  have := h (F.prime w) ⟨S.mem_primes.2 st, deep_prime d⟩ (m * g * m⁻¹) (conj_mem_Dec hg)
  let f : F.G →* Multiplicative (ZMod p) := .mk' (fun x => .ofAdd (η x)) hη.1
  have e : f (m * g * m⁻¹) = 1 := congrArg Multiplicative.ofAdd this
  rw [map_mul, map_mul, map_inv, mul_comm (f m), mul_inv_cancel_right] at e
  exact congrArg Multiplicative.toAdd e

theorem eq_on_ker (ok : Ok n b S) {f f' : F.G →* z.k} (a : IsCont (Y n b S) fun g => f g)
    (a' : IsCont (Y n b S) fun g => f' g) (k : clKer F.G S.set ≤ f.eqLocus 1) (k' : clKer F.G S.set ≤ f'.eqLocus 1)
    (h : ∀ v ∈ S.primes, Deep v → ∀ g ∈ Dec v, f g = f' g) {g : F.G} (hg : F.ε g = 1) : f g = f' g := by
  refine mem_of_l1 (V := {w | w ∈ S.primes ∧ Deep w}) (exists_eq_smul_sigma_of_vanish_on_deep ok) (isClosed_eqLocus a a')
    (clKer_le_eqLocus k k') (fun w hw => hw.2) (fun w hw x hx => ?_) hg
  exact h w hw.1 hw.2 x hx

theorem isTest_ne {κ : Type} (s : Finset κ) {f : F.G →* z.k} {f' : κ → F.G →* z.k}
    (a : IsCont (Y n b S) fun g => f g) (a' : ∀ j ∈ s, IsCont (Y n b S) fun g => f' j g)
    (k : clKer F.G S.set ≤ f.eqLocus 1) (k' : ∀ j ∈ s, clKer F.G S.set ≤ (f' j).eqLocus 1)
    (ne : ∃ g, F.ε g = 1 ∧ ∀ j ∈ s, f g ≠ f' j g) : IsTest S {g | ∀ j ∈ s, f g ≠ f' j g} := by
  have inv : ∀ (φ : F.G →* z.k) (g x : F.G), φ (x * g * x⁻¹) = φ g := fun φ g x => by
    rw [map_mul, map_mul, mul_comm (φ x), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  refine ⟨?_, fun g hg x j hj => by rw [inv, inv]; exact hg j hj, fun g hg x hx j hj => ?_,
    let ⟨g, e, h⟩ := ne; ⟨g, h, e⟩⟩
  · have : {g | ∀ j ∈ s, f g ≠ f' j g} = ⋂ j ∈ s, ((f.eqLocus (f' j) : Subgroup F.G) : Set F.G)ᶜ := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_iInter, Set.mem_compl_iff]
      rfl
    rw [this]
    exact isOpen_biInter_finset fun j hj => (isClosed_eqLocus a (a' j hj)).isOpen_compl
  · have u : x ∈ clKer F.G S.set := by
      obtain ⟨w, hw, i⟩ := hx
      exact Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 w hw i
    rw [map_mul, map_mul, show f x = 1 from k u, show f' j x = 1 from k' j hj u, mul_one, mul_one]
    exact hg j hj

end ArtinAllFields.Gal.CharacterFamilies
