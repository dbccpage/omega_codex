import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.ZetaExpansion
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.RanksAndHeights
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Links.Product
noncomputable section
namespace ArtinAllFields.EisensteinLadder.LinkLocus
open ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}

variable (O S) in
def eqs (i : Fin 3) : Iwasawa O S.LevelClassGroup := mapCoeff S.LevelClassGroup (padicIntHom p O) (![(p : S.Λ), S.zeta, S.zeta'] i)

theorem on_iff {𝔭 : Ideal (Iwasawa O S.LevelClassGroup)} (h : 𝔭.IsPrime) : IsLinkLocusPrime 𝔭 ↔ ∀ i, eqs O S i ∈ 𝔭 :=
  ⟨fun o i => by fin_cases i; exacts [o.2.2, o.2.3, o.2.4], fun H => ⟨h, h.comap _, H 0, H 1, H 2⟩⟩

theorem Adds.exists_raise {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → F.Prime} {τ φ x P} {𝔫 : Ideal (Iwasawa O T.LevelClassGroup)} (h : Adds U T v τ φ)
    (g : Graph (eqs O T) x (fun i => of O (T.toCl (τ i)) - 1) P 𝔫) : ∃ 𝔴, Ideal.IsPrime 𝔴 ∧ (p : Iwasawa O U.LevelClassGroup) ∈ 𝔴 ∧ raise 𝔴 h.le = 𝔫 :=
  have s := push_surjective (A := O) (φ := Lev.lower h.le) (Cl.map_surjective _ _)
  have := g.2
  ⟨_, Ideal.map_isPrime_of_surjective s (h.ker_le g.y_mem),
    by simpa [eqs] using Ideal.mem_map_of_mem (push O (Lev.lower h.le)) (Ideal.mem_comap.1 (g.le (g.on 0))),
    (Ideal.comap_map_of_surjective _ s _).trans (sup_eq_left.2 (h.ker_le g.y_mem))⟩

theorem Adds.on {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → F.Prime} {τ φ P} {𝔴 : Ideal (Iwasawa O U.LevelClassGroup)} (h : Adds U T v τ φ)
    (g : Graph (eqs O T) (fun i => of O (T.toCl (φ i)) - 1) (fun i => of O (T.toCl (τ i)) - 1) P (raise 𝔴 h.le))
    (fr : IsFreeFamily p (Sum.elim (fun i => T.toCl (τ i)) fun i => T.toCl (φ i)))
    (nz : ∀ i, of ℤ_[p] (U.toCl (φ i)) - 1 ∈ nonZeroDivisors U.Λ) (pr : 𝔴.IsPrime) (hp : (p : Iwasawa O U.LevelClassGroup) ∈ 𝔴) : IsLinkLocusPrime 𝔴 := by
  obtain ⟨a, a', e, e', H⟩ := h.exists_form fr nz
  have m : a ∅ ∈ zp (raise 𝔴 h.le) := g.coeff_mem 1 (c := fun J => mapCoeff _ (padicIntHom p O) (a J)) (by simp [eqs, e])
  have m' : a' ∅ ∈ zp (raise 𝔴 h.le) := g.coeff_mem 2 (c := fun J => mapCoeff _ (padicIntHom p O) (a' J)) (by simp [eqs, e'])
  rw [zp_raise_eq_comap] at m m'
  exact ⟨pr, pr.comap _, by simpa [zp], (H _ m m').1, (H _ m m').2⟩

theorem le_of_raise {𝔞 𝔟 : Ideal (Iwasawa O U.LevelClassGroup)} (l : U ≤ T) (h : raise 𝔞 l ≤ raise 𝔟 l) : 𝔞 ≤ 𝔟 :=
  (Ideal.comap_le_comap_iff_of_surjective _ (push_surjective (A := O) (φ := Lev.lower l) (Cl.map_surjective _ _)) _ _).1 h

theorem Graph.raise [IsCM O] {ι : Type} [Fintype ι] [DecidableEq ι] {τ φ : ι → F.G} {P} {𝔫 : Ideal (Iwasawa O S.LevelClassGroup)}
    (g : Graph (eqs O S) (fun i => of O (S.toCl (φ i)) - 1) (fun i => of O (S.toCl (τ i)) - 1) P 𝔫) (l : S ≤ T) :
    ∃ P', ∃ 𝔴 ≤ raise 𝔫 l, Graph (eqs O T) (fun i => of O (T.toCl (φ i)) - 1) (fun i => of O (T.toCl (τ i)) - 1) P' 𝔴 ∧
      𝔴.height ≤ 3 + Fintype.card ι ∧ ∀ 𝔷, P.comap MvPolynomial.C ≤ 𝔷 → Joined (raise 𝔷 l) 𝔴 := by
  have o := ((on_iff (g.1.comap MvPolynomial.C)).2 g.on).raise l
  obtain ⟨P', lP', 𝔴, le, g', ht⟩ := (g.comap (push O (Lev.lower l)).toRingHom (s' := eqs O T) (x' := fun i => of O (T.toCl (φ i)) - 1)
    (y' := fun i => of O (T.toCl (τ i)) - 1) (by simpa [LinkLocus.raise] using (on_iff o.1).1 o) (by simp [lower_toCl l]) (by simp [lower_toCl l])).cut
  exact ⟨P', 𝔴, le, g', ht, fun 𝔷 h => ⟨_, (on_iff (g'.1.comap MvPolynomial.C)).2 g'.on,
    fun r a => Ideal.mem_comap.2 (h (by simpa using lP' a)), fun r a => by simpa using g'.le a⟩⟩

theorem exists_drop {A} (hF : F.IsBase (n + 1) A) (hS : S.IsDeep) (hf : S.Full) {B : Type} [CommRing B] [IsLocalRing B] [IsDomain B]
    (z : Pt O S.LevelClassGroup B) [IsLocalHom z] (hz : S.IsLink (zp (RingHom.ker z)))
    (hc : ∀ w : Place p, w.IsDeep F.G → ∃ φ : F.G, w.IsFrob F.G φ ∧ ∀ τ : F.G, ↑τ ∈ w.I →
      ∃ c ∈ maximalIdeal B, (z.chr (S.toCl τ) : B) - 1 = c * (z.chr (S.toCl φ) - 1)) :
    ∃ 𝔩 : Ideal (Iwasawa O (Gal.wildLev F).LevelClassGroup), 𝔩.IsPrime ∧ IsPlain _ (zp 𝔩) ∧
      ∀ U : F.Lev, U.IsDeep → (∀ w ∈ S, w ∈ U → w ∈ pPlaces p) → Gal.HomsTrivialOffAreMultiples (S ⊔ U) S.primes →
        ∃ 𝔴 ≤ raise 𝔩 (Gal.wildLev_le U), IsLinkLocusPrime 𝔴 ∧ 𝔴.height ≤ 3 ∧
          Joined (raise (RingHom.ker z) (le_sup_left : S ≤ S ⊔ U)) (raise 𝔴 le_sup_right) := by
  have := IsCoef.isDomain (O := O)
  have : IsPrincipalIdealRing O := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain O) (maximalIdeal O).IsPrincipal (by simp)
    (IsPrincipalIdealRing O) (by simp)).1 ⟨_, IsCoef.maximalIdeal_eq⟩
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ O
  let Q := S.primes.filter fun v => ¬ Gal.Wild v
  have q (i : Q) := Finset.mem_filter.1 i.2
  have m (i : Q) := S.mem_primes.1 (q i).1
  have d (i : Q) := (hS _ (m i)).resolve_left (q i).2
  have card : Fintype.card Q = Gal.tamePrimeCount S.primes := Fintype.card_coe _
  choose φ fr ch using fun i => hc _ (d i)
  have (i : Q) : ∃ τ : F.G, Marked.IsDeep ⟨i.1.place, τ, φ i⟩ F.G :=
    let ⟨τ, h⟩ := Cheb.exists_isTau F.K i.1.place; ⟨⟨τ, h.1.2⟩, ⟨(d i).1, h, fr i⟩, d i⟩
  choose τ deep using this
  choose c cm ce using fun i => ch i (τ i) (deep i).isTau.1.1
  have adds (U : F.Lev) (hd : ∀ w ∈ S, w ∈ U → w ∈ pPlaces p) : Adds U (S ⊔ U) (Subtype.val : Q → _) τ φ :=
    ⟨Subtype.val_injective, deep, fun i a => (q i).2 (hd _ (m i) a), fun w => ⟨fun a => (em _).imp_right fun u =>
      ⟨⟨_, Finset.mem_filter.2 ⟨S.prime_mem_primes.2 (Or.resolve_right a u), fun x => u (U.prime_mem_primes.1 (x.mem U))⟩⟩, rfl⟩,
      fun a => a.symm.imp_left fun ⟨i, e⟩ => S.prime_mem_primes.1 (e ▸ (q i).1)⟩⟩
  have g : Graph (eqs O S) (fun i => of O (S.toCl (φ i)) - 1) (fun i => of O (S.toCl (τ i)) - 1) (RingHom.ker (MvPolynomial.eval₂Hom z c))
      ((maximalIdeal B).comap z) := by
    have k := RingHom.ker_isPrime z
    refine ⟨RingHom.ker_isPrime _, inferInstance, by simpa using (on_iff k).1 ⟨k, hz.prime, hz.p_mem, hz.zeta_mem, hz.zeta'_mem⟩,
      fun i => by simpa [Pt.coe_chr] using sub_eq_zero.2 (ce i), fun i a => hz.free _ (m i) fun g hg => ?_, fun f a => ?_⟩
    · have a : (z.chr (S.toCl (φ i)) : B) - 1 = 0 := by simpa [Pt.coe_chr] using a
      have b := ce i
      rw [a, mul_zero] at b
      have := (augIdeal_le (s := {S.toCl (τ i), S.toCl (φ i)}) (I := RingHom.ker z)).2 (by simpa using ⟨b, a⟩)
      rw [← augIdeal_topologicalClosure] at this
      obtain ⟨y, hy, e⟩ := (deep i).toIsOver.D_le
        (H := ((Subgroup.closure {S.toCl (τ i), S.toCl (φ i)}).topologicalClosure.comap S.toCl.toMonoidHom).map F.G.subtype)
        (F.K.isClosed.isClosedMap_subtype_val _ (isClosed_closure.preimage S.toCl.continuous))
        ⟨τ i, subset_closure (Subgroup.subset_closure (.inl rfl)), rfl⟩ ⟨φ i, subset_closure (Subgroup.subset_closure (.inr rfl)), rfl⟩ ⟨hg, g.2⟩
      obtain rfl := Subtype.ext e
      simpa [zp] using augIdeal_le.1 this (S.toCl y) hy
    · simpa using (mem_iff_const (W := (maximalIdeal B).comap (MvPolynomial.eval₂Hom z c)) (fun i => by simpa using cm i) f).1 (Ideal.ker_le_comap _ a)
  obtain ⟨P, lP, _, -, g, ht⟩ := g.cut
  have a₀ := adds (Gal.wildLev F) fun _ _ => id
  rw [sup_eq_left.2 (Gal.wildLev_le S)] at a₀
  obtain ⟨𝔩, pr, hp, rfl⟩ := a₀.exists_raise g
  refine ⟨𝔩, pr, isPlain_of_height hF hS hf a₀.le hp (card ▸ ht), fun U hU hd h1 => ?_⟩
  obtain ⟨P', _, le, g', ht, J⟩ := g.raise (le_sup_left : S ≤ S ⊔ U)
  obtain ⟨𝔴, pr, hp, rfl⟩ := (adds U hd).exists_raise g'
  obtain ⟨fr, nz⟩ := isFree hS hU hd h1 Subtype.val_injective (q · |>.1) deep
  rw [height_raise hS hU hd h1 hf, card] at ht
  refine ⟨𝔴, le_of_raise (adds U hd).le ?_, (adds U hd).on g' fr nz pr hp, (ENat.add_le_add_iff_right (ENat.coe_ne_top _)).1 ht,
    J _ fun r a => by simpa using lP a⟩
  rwa [raise_raise] at le ⊢

end ArtinAllFields.EisensteinLadder.LinkLocus
