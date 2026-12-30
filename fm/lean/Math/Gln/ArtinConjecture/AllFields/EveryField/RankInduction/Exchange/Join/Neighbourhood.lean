import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.NeighbourhoodExistence
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.GoodMapsDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
namespace ArtinAllFields.EF.RankInduction₂.Ex
open IsLocalRing Function
variable {O A T B H K : Type} [CommRing O] [CommRing A] [CommRing T] [CommRing B] [CommRing H] [Field K] {ι : A →+* T} {N J 𝔮 𝔮' : Ideal T}

theorem exists_isNbhd' [IsRegularLocalRing A] (fin : ((Ideal.Quotient.mk N).comp ι).Finite) (q : 𝔮.IsPrime) (le : N ≤ 𝔮) (ch : CharZero (T ⧸ 𝔮))
    (un : 𝔮 ≤ sat (N ⊔ (𝔮.comap ι).map ι) 𝔮) : ∃ (B H : Type) (_ : CommRing B) (_ : CommRing H) (_ : ArtinSoluble.CA.IsCNL B) (ρ : A →+* B) (π : B →+* H) (g : _),
      IsRegularLocalRing B ∧ IsNbhd ι N 𝔮 ρ π g ∧ NeighbourhoodExistence.Lifts ρ := by
  let := ι.toAlgebra
  have : Module.Finite A (T ⧸ N) := fin
  simp only [and_comm (b := NeighbourhoodExistence.Lifts _)]
  exact NeighbourhoodExistence.main le fun _ m => (mem_sat q).1 (un m)

theorem exists_isNbhd [IsRegularLocalRing A] (fin : ((Ideal.Quotient.mk N).comp ι).Finite) (q : 𝔮.IsPrime) (le : N ≤ 𝔮) (ch : CharZero (T ⧸ 𝔮))
    (un : 𝔮 ≤ sat (N ⊔ (𝔮.comap ι).map ι) 𝔮) : ∃ (B H : Type) (_ : CommRing B) (_ : CommRing H) (_ : ArtinSoluble.CA.IsCNL B) (ρ : A →+* B) (π : B →+* H) (g : _),
      IsRegularLocalRing B ∧ IsNbhd ι N 𝔮 ρ π g :=
  let ⟨B, H, _, _, c, ρ, π, g, r, h, _⟩ := exists_isNbhd' fin q le ch un; ⟨B, H, _, _, c, ρ, π, g, r, h⟩

namespace IsNbhd
variable [IsLocalRing B] {ρ : A →+* B} {π : B →+* H} {g : T →+* H} (h : IsNbhd ι N 𝔮 ρ π g)
include h

theorem isLocalRing : IsLocalRing H :=
  have : Nontrivial H := ⟨g 0, 1, fun e => (h.unit 0).1 (e ▸ isUnit_one) 𝔮.zero_mem⟩
  .of_surjective' π h.surj

theorem map_eq [IsLocalRing H] : 𝔮.map g = maximalIdeal H := le_antisymm (Ideal.map_le_of_le_comap fun t m u => (h.unit t).1 u m) <| by
  rw [← map_maximalIdeal_of_surjective π h.surj, ← h.max, Ideal.map_map]
  exact Ideal.map_le_of_le_comap fun a m => show π (ρ a) ∈ 𝔮.map g from h.comm a ▸ 𝔮.mem_map_of_mem g m

theorem stalk [𝔮.IsPrime] (l : N ≤ J) (l' : J ≤ 𝔮) : ∃ (_ : IsLocalRing (NeighbourhoodExistence.Stalk J 𝔮)) (_ : IsLocalRing (H ⧸ J.map g)) (f : NeighbourhoodExistence.Stalk J 𝔮 →+* H ⧸ J.map g),
    f.Flat ∧ (maximalIdeal _).map f = maximalIdeal _ ∧ ∀ t, f (Ideal.Quotient.mk _ (algebraMap T _ t)) = Ideal.Quotient.mk _ (g t) := by
  have := h.isLocalRing
  have := NeighbourhoodExistence.local_quot ((Ideal.map_mono l').trans h.map_eq.le)
  have k := NeighbourhoodExistence.local_quot ((Ideal.map_mono l').trans (Localization.AtPrime.map_eq_maximalIdeal (I := 𝔮)).le)
  obtain ⟨f, fl, e⟩ := NeighbourhoodExistence.flat_loc (Algebra.algebraMapSubmonoid (T ⧸ J) 𝔮.primeCompl) (NeighbourhoodExistence.Stalk J 𝔮) (f := Ideal.quotientMap (J.map g) g Ideal.le_comap_map)
    (NeighbourhoodExistence.flat_quot h.flat' (Ideal.Quotient.factor_surjective l) (by rw [Ideal.Quotient.factor_ker, Ideal.map_map]; rfl) (by rintro ⟨_⟩; rfl))
    (by rintro _ ⟨t, m, rfl⟩; exact ((h.unit t).2 m).map (Ideal.Quotient.mk _))
  refine ⟨k, this, f, fl, ?_, fun t => e (Ideal.Quotient.mk J t)⟩
  rw [← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective, ← h.map_eq,
    ← Localization.AtPrime.map_eq_maximalIdeal]
  simp only [Ideal.map_map]
  exact congrArg (Ideal.map · 𝔮) (RingHom.ext fun t => e (Ideal.Quotient.mk J t))

theorem twist {α : A →+* A} {β : T →+* T} (a : Bijective α) (b : Bijective β) (c : ∀ x, ι (α x) - β (ι x) ∈ N) :
    IsNbhd ι (N.comap β) (𝔮.comap β) (ρ.comp α) π (g.comp β) := by
  have := h.prime
  have cm (x) : g (β (ι x)) = g (ι (α x)) := ((RingHom.sub_mem_ker_iff g).1 (h.ker _ (c x))).symm
  refine ⟨inferInstance, fun x => (cm x).trans (h.comm _), h.surj, .comp (.of_bijective a) h.flat, ?_, fun _ => h.unit _, fun _ => h.ker _, ?_,
    fun x => b.2.exists₂.1 (h.res x), ?_⟩
  · rw [show (𝔮.comap β).comap ι = (𝔮.comap ι).comap α from Ideal.ext fun x => not_iff_not.1 (by simp only [Ideal.mem_comap, ← h.unit, cm]),
      ← Ideal.map_map, Ideal.map_comap_of_surjective _ a.2, h.max]
  · convert RingHom.Flat.comp (.of_bijective ⟨Ideal.quotientMap_injective (I := N) (f := β), Ideal.quotientMap_surjective b.2⟩) h.flat' using 1
    exact Ideal.Quotient.ringHom_ext rfl
  obtain ⟨γ, l, r⟩ : ∃ γ : T →+* T, (∀ x, γ (β x) = x) ∧ ∀ x, β (γ x) = x := let e := RingEquiv.ofBijective β b; ⟨e.symm, e.left_inv, e.right_inv⟩
  obtain ⟨m, x, t, e, k⟩ := h.loc
  refine ⟨m, x, γ ∘ t, by simpa [r], fun C _ π' g' u v s y e => ?_⟩
  have z : N ≤ RingHom.ker (g'.comp γ) := fun x m => v (show β (γ x) ∈ N by rwa [r])
  simpa [l] using k C π' _ (a.2.forall.2 fun x => ((RingHom.sub_mem_ker_iff _).1 (z (c x))).trans (by simp [l, u])) z (β s) y e

theorem germ_max : germ π g 𝔮 = maximalIdeal B := by
  have := h.isLocalRing
  rw [germ, h.map_eq]; exact eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective π h.surj)

theorem comap_map (l : N ≤ J) : (J.map g).comap g = sat J 𝔮 := by
  have q := h.prime
  refine Ideal.ext fun t => .trans ⟨fun m => ?_, fun ⟨u, n, m⟩ => (Ideal.unit_mul_mem_iff_mem _ ((h.unit u).2 n)).1 (map_mul g u t ▸ J.mem_map_of_mem g m)⟩ (mem_sat q).symm
  by_cases l' : J ≤ 𝔮
  · obtain ⟨_, _, f, fl, mx, e⟩ := h.stalk l l'
    refine (IsLocalization.algebraMap_mem_map_algebraMap_iff 𝔮.primeCompl (Localization.AtPrime 𝔮) J t).1 (Ideal.Quotient.eq_zero_iff_mem.1 (NeighbourhoodExistence.injective fl mx ?_))
    rw [e, map_zero]; exact Ideal.Quotient.eq_zero_iff_mem.2 m
  · exact (Set.not_subset.1 l').imp fun u m => ⟨m.2, J.mul_mem_right _ m.1⟩

theorem regular [IsNoetherianRing B] (l : N ≤ J) (r : RegAt J 𝔮) : IsRegularLocalRing (B ⧸ germ π g J) := by
  obtain ⟨q, r⟩ := r
  obtain ⟨_, _, f, fl, mx, -⟩ := h.stalk l <| by_contra fun n =>
    Ideal.Quotient.nontrivial_iff.1 r.toNontrivial (IsLocalization.AtPrime.map_eq_top_of_not_le (S := Localization.AtPrime 𝔮) n)
  have := isNoetherianRing_of_surjective _ _ π h.surj
  have := NeighbourhoodExistence.regular fl mx
  exact .of_ringEquiv (RingEquiv.ofBijective _ ⟨Ideal.quotientMap_injective (I := J.map g) (f := π), Ideal.quotientMap_surjective h.surj⟩).symm

theorem exists_over (q : 𝔮'.IsPrime) (l : N ≤ 𝔮') (l' : 𝔮' ≤ 𝔮) : ∃ (K : Type) (_ : Field K) (f : H →+* K), RingHom.ker (f.comp g) = 𝔮' := by
  obtain ⟨P, _, e⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime 𝔮').1 <| (h.comap_map l).trans <| (le_sat h.prime).antisymm' fun _ m =>
    ((mem_sat h.prime).1 m).elim fun _ k => (q.mem_or_mem k.2).resolve_left fun m => k.1 (l' m)
  exact ⟨P.ResidueField, inferInstance, algebraMap _ _, by rw [← RingHom.comap_ker, P.ker_algebraMap_residueField, e]⟩

theorem exists_centre {g' : T →+* K} (e : RingHom.ker g' = 𝔮) : ∃ f : H →+* K, f.comp g = g' ∧ RingHom.ker (f.comp π) = maximalIdeal B := by
  have := h.prime; have := h.isLocalRing
  have lift {K : Type} [Field K] (f : T →+* K) (e : ∀ t, f t = 0 ↔ t ∈ 𝔮) : ∃ j : 𝔮.ResidueField →+* K, ∀ t, j (algebraMap _ _ t) = f t :=
    ⟨Ideal.ResidueField.lift 𝔮 f (fun t => (e t).2) fun t n => Ne.isUnit (mt (e t).1 n), fun _ => Ideal.ResidueField.lift_algebraMap ..⟩
  have z (t) : residue H (g t) = 0 ↔ t ∈ 𝔮 := by simp [h.unit]
  obtain ⟨i, hi⟩ := lift ((residue H).comp g) z
  obtain ⟨j, hj⟩ := lift g' (SetLike.ext_iff.1 e)
  let E := RingEquiv.ofBijective i ⟨i.injective, residue_surjective.forall.2 fun x => by
    obtain ⟨a, b, n, k⟩ := h.res x
    refine ⟨algebraMap _ _ a / algebraMap _ _ b, ?_⟩
    rw [map_div₀, hi, hi]
    exact div_eq_of_eq_mul (mt (z b).1 n) (((Ideal.Quotient.eq (I := maximalIdeal H)).2 k).symm.trans (mul_comm (residue H (g b)) (residue H x)))⟩
  refine ⟨(j.comp E.symm.toRingHom).comp (residue H), RingHom.ext fun t => (congrArg j (E.symm_apply_eq.2 (hi t).symm)).trans (hj t), ?_⟩
  rw [← h.germ_max, germ, h.map_eq]; ext; simp

theorem indep [Algebra O T] {c} {t : Fin c → T} {x : Fin c → B} (l : N ≤ J) (l' : J ≤ 𝔮) (m : ∀ i, t i ∈ 𝔮) (e : ∀ i, π (x i) = g (t i))
    (d : Fin c → Tan (Ideal.Quotient.mkₐ O 𝔮) J) (det : (Matrix.of fun i k => (d i).1 (t k)).det ≠ 0) : Indep (germ π g J) x := by
  have q := h.prime
  have gm {I i} : x i ∈ germ π g I ↔ t i ∈ (I.map g).comap g := by simp only [germ, Ideal.mem_comap, e]
  refine ⟨fun i => h.germ_max ▸ gm.2 (Ideal.le_comap_map (m i)), fun a s i u => ?_⟩
  set M := Matrix.of fun i k => (d i).1 (t k)
  obtain ⟨⟨δ, mul, zero⟩, v⟩ : ∃ δ : Tan (Ideal.Quotient.mkₐ O 𝔮) J, ∀ k, δ.1 (t k) = (M.adjugate * M) i k := ⟨∑ j, M.adjugate i j • d j, by simp [Matrix.mul_apply, M]⟩
  simp only [Matrix.adjugate_mul] at v
  replace mul (a) {b} (m : b ∈ 𝔮) : δ (a * b) = Ideal.Quotient.mk 𝔮 a * δ b := by simp [mul, Ideal.Quotient.eq_zero_iff_mem.2 m]
  let I : Ideal T := ⟨⟨⟨{t | t ∈ 𝔮 ∧ δ t = 0}, fun a b => ⟨add_mem a.1 b.1, by simp [a.2, b.2]⟩⟩, by simp⟩, fun r _ a => ⟨𝔮.smul_mem r a.1, by simp [mul r a.1, a.2]⟩⟩
  have one : J ≤ I := fun t m => ⟨l' m, zero t m⟩
  have two : 𝔮 * 𝔮 ≤ I := Ideal.mul_le.2 fun a m b n => ⟨𝔮.mul_mem_left a n, by rw [mul a n, Ideal.Quotient.eq_zero_iff_mem.2 m, zero_mul]⟩
  replace s : _ ∈ germ π g I := sup_le (a := germ π g J) (b := maximalIdeal B ^ 2) (c := germ π g I) (Ideal.comap_mono (Ideal.map_mono one)) (by
    rw [← h.germ_max, sq]; exact (Ideal.le_comap_mul π).trans (Ideal.comap_mono ((Ideal.map_mul g 𝔮 𝔮).ge.trans (Ideal.map_mono two)))) s
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Ideal.add_mem_iff_left, Ideal.unit_mul_mem_iff_mem _ u, gm, h.comap_map (l.trans one), mem_sat q] at s
  · obtain ⟨r, n, -, k⟩ := s
    simp [mul r (m i), v, det, Ideal.Quotient.eq_zero_iff_mem, n] at k
  · exact sum_mem fun k n => Ideal.mul_mem_left _ _ (gm.2 (Ideal.le_comap_map ⟨m k, by simp [v, (Finset.ne_of_mem_erase n).symm]⟩))

end ArtinAllFields.EF.RankInduction₂.Ex.IsNbhd
