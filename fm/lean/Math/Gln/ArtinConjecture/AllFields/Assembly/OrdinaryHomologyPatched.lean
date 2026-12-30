import Gln.ArtinConjecture.AllFields.Assembly.OrdinaryHomologyTameLevel
import Gln.ArtinConjecture.AllFields.Assembly.ConstantFieldAnnihilator
import Gln.ArtinConjecture.AllFields.Assembly.Patching
import Gln.ArtinConjecture.AllFields.Assembly.ArtinMap
noncomputable section
open scoped Classical
namespace ArtinAllFields.Top
open ArtinSoluble IsLocalRing Const NumberField
open ArtinSoluble.C.Zeta (pl)
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {W : Type} [CommRing W] [IsCoef p W]

theorem Entry.exists_chr {Pa : CyclicPatchedModules.Patched E W} {F F' : Fld E} {le : F' ≤ F} {n : ℕ} {O : Type} [CommRing O] [Algebra ℤ_[p] O]
    {r : MatRep F.G (Fin (n + 1)) O} {u S} (G : Entry Pa le r u S) {K : IntermediateField ℚ Qb} [NumberField K] {c : Chr K (n + 1) O} {θ}
    (hK : F'.K = .ofField p K) (bel : BelongsS r u c θ) {P v} (e : pl K P = v) (hv : v ∈ c.S) (hP : Place.ofQ p P ∈ S) (i : Fin (n + 1)) :
    ∃ χ₀ : (v.adicCompletion K)ˣ →* G.R, ∀ a ∈ c.A v,
      c.χ v i a = G.sp (χ₀ a) * algebraMap ℤ_[p] O (Cx.eps p .univ ℤ_[p] (idele v a)) ^ i.rev.1 ∧
      G.δ.chr (S.emb (idx E (F'.prime (.ofQ p P)).place i) (recAt S v a)) = G.π (χ₀ a) := by
  subst e
  have : idx E (F'.prime (.ofQ p P)).place i = idx E (.ofQ p P) i := if_congr (by
    rw [← F'.mover_smul]
    refine IsStable.smul_mem_iff (K := F'.G) ?_ (F'.mover_mem _)
    rintro g hg _ ⟨h, m, rfl⟩; exact ⟨g * h, E.E.toSubgroup.mul_mem (F'.le hg) m, mul_smul ..⟩) rfl rfl
  rw [this]
  have un := StageAnnihilator.le_units_of_compact (bel.small _ hv).1
  have wd : (p : 𝓞 K) ∈ (pl K P).asIdeal ↔ Place.ofQ p P ∈ pPlaces p := (StageFunctoriality.place_mem_wild_iff (p := p) (K := K) (u := P)).trans StageFunctoriality.ofQ_wild.symm
  by_cases w : (p : 𝓞 K) ∈ (pl K P).asIdeal
  · have val (g : (C.Zeta.ArtinReciprocity.pt K P).W) := G.wild _ (wd.1 w) ⟨_, (mem_D hK g).2⟩ (mem_D hK g).1 (idx E (.ofQ p P) i)
    simp only [← recAt_localReciprocity S hK] at val
    have inj : Function.Injective fun y : G.R => G.π y := G.injective.of_comp.comp Subtype.val_injective
    let ξ := (Units.coeHom _).comp (G.δ.chr.comp ((S.emb (idx E (.ofQ p P) i)).toMonoidHom.comp (recAt S (pl K P))))
    have : ∀ a, ∃ y : G.R, G.π y = ξ a := (WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (C.Zeta.ArtinReciprocity.pt K P)).forall.2 fun g => (val g).imp fun _ => And.left
    choose f hf using this
    refine ⟨⟨⟨f, inj (by simp only [hf, ξ.map_one]; simp)⟩, fun a b => inj (by simp only [Subalgebra.coe_mul, G.π.map_mul, hf, ξ.map_mul])⟩,
      fun a ha => ⟨?_, (hf a).symm⟩⟩
    obtain ⟨g, hg, rfl, ep⟩ := exists_inertia hK P (un ha)
    obtain ⟨art, is, h⟩ := exists_isArtin
    obtain ⟨y, e, s⟩ := val g
    obtain rfl := inj (e.trans (hf _).symm)
    exact (bel.chr art is _ w _ ha P g.1 (le (mem_D hK g).2) (h K P g hg) i).trans
      (congrArg₂ (fun x (y : ℤ_[p]ˣ) => x * algebraMap ℤ_[p] O y ^ i.rev.1) s ep).symm
  · refine ⟨1, fun a ha => ?_⟩
    obtain ⟨g, hg, e, ep⟩ := exists_inertia hK P (un ha)
    have m : ofAbsGaloisRat p g.1 ∈ (Place.ofQ p P).I := by
      rw [Place.ofQ, Place.I_ofSeq]; exact ofSeq_mem_limSub (.of_forall fun _ => hg)
    rw [bel.tame _ hv w a ha, ep, Place.eps_eq_one_of_mem_I (mt wd.2 w) m, ← e, recAt_localReciprocity S hK, G.fixed _ hP (mt wd.2 w) 
      ⟨P.char, Cheb.char_eq_const.2 (.of_forall fun _ => rfl)⟩ _ m]
    simp

theorem enters [Algebra ℤ_[p] W] (κ : Pat.KroneckerClassFamily E W) : Enters (Pat.real κ) := by
  intro F F' le n O _ _ _ _ _ _ r u S G K _ c θ hK lev bel
  by_contra! abs
  have mem (v) : prime F' v ∈ S.primes ↔ v ∈ c.S := by rw [prime, S.prime_mem_primes, lev, pl_pick_eq_self]
  have fx (v : Cx.Pl K) : (prime F' v).place.IsFixed := ⟨(pick v).char, by rw [prime, ← F'.mover_smul, Place.char_smul]; exact Cheb.char_eq_const.2 (.of_forall fun _ => rfl)⟩
  have im : c.S.image (prime F') = {w ∈ S.primes | w.place.IsFixed} := by
    ext w; rw [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨v, h, e⟩ => e ▸ ⟨(mem v).2 h, fx v⟩, fun h => (exists_of_fixed hK h.2).imp fun v (e : prime F' v = w) => ⟨(mem v).1 (e ▸ h.1), e⟩⟩
  obtain ⟨J, hJ, hS, cd⟩ : ∃ J : Finset F'.Prime, (∀ w ∈ J, w ∈ S.primes ∧ ¬ w.place.IsFixed) ∧ S.primes = c.S.image (prime F') ∪ J ∧
      c.S.card + Fintype.card J = S.primes.card := by
    refine ⟨{w ∈ S.primes | ¬ w.place.IsFixed}, fun _ => Finset.mem_filter.1, by rw [im, Finset.filter_union_filter_not_eq], ?_⟩
    rw [← c.S.card_image_of_injective (f := prime F') fun v w e => ?_, im, Fintype.card_coe, Finset.card_filter_add_card_filter_not]
    obtain ⟨m, a, b⟩ := ((eventually_pl_prime_seq_eq hK v).and (eventually_pl_prime_seq_eq hK w)).exists
    exact a.symm.trans (e ▸ b)
  have dp (w : J) := G.deep w (hJ w w.2).1 (hJ w w.2).2
  have : Finite (ResidueField G.Y) := by
    have : CharP (ResidueField G.Y) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 ((residue_eq_zero_iff _).2 G.spec.p_mem)
    exact .of_surjective (ZMod.castHom (dvd_refl p) _) (residue_surjective.forall.2 fun y => (G.int y).elim fun a h =>
      ⟨a, (map_intCast _ a).trans (Ideal.Quotient.eq.2 h).symm⟩)
  obtain ⟨Γ₁, _, _, _, δ₁, x₁, _, e₁, sees⟩ := G.sees
  obtain ⟨Γ, _, _, _, ι₁, x, rfl, rg⟩ := exists_params G.spec.p_mem G.int G.π x₁
  obtain ⟨ι, hι, ex⟩ : ∃ ι, ι₁.comp δ₁ = ι ∧ x.pull ι = G.δ := ⟨_, rfl, by rw [← e₁, Pt.pull_pull]⟩
  obtain ⟨Z, _, ρ, f, j, su, inj, eq, ej⟩ : ∃ (Z : Type) (_ : CommRing Z) (ρ : Pt ℤ_[p] Γ Z) (f : Z →+* G.Z) (j : G.Y →+* Z),
      Function.Surjective ρ ∧ Function.Injective f ∧ (∀ μ, x.zp μ = f (ρ μ)) ∧ f.comp j = G.π :=
    ⟨RingHom.range x.zp, inferInstance, RingHom.rangeRestrict _, Subring.subtype _, G.π.codRestrict _ rg, RingHom.rangeRestrict_surjective _,
      Subtype.val_injective, fun _ => rfl, rfl⟩
  have fj (y) : f (j y) = G.π y := RingHom.congr_fun ej y
  have fχ (a) : f ((ρ.chr.comp ι.toMonoidHom) a) = G.δ.chr a := by rw [← ex, Pt.chr_pull, ← x.character_padicIntPoint]; exact (eq _).symm
  obtain ⟨m, t, fix, m0, ⟨y, ne, ey⟩, st⟩ := exists_isNullAtAlmostAllStages (S := S) hK G.spec bel.small bel.mem J hS
    (fun v h k => h ((mem v).1 (S.mem_primes.2 k))) j (ρ.chr.comp ι.toMonoidHom)
    (fun v hv i => (G.exists_chr hK bel (pl_pick_eq_self v) hv (by rwa [lev, pl_pick_eq_self]) i).imp fun χ h a ha =>
      ⟨(h a ha).1, inj (by rw [fχ, fj]; exact (h a ha).2)⟩) (fun w h => (dp ⟨w, h⟩).1)
    (fun w => (dp w).2.2.imp fun η h => ⟨h.1, fun i => inj (by
      rw [fχ, map_add, map_one, Polynomial.hom_eval₂, fχ, ← RingHom.comp_assoc, ej, h.2])⟩) (Θ := G.θ) (θ := θ) (fun z h => by
      obtain ⟨g, a, b⟩ := exists_frob hK (pick z.1)
      rw [prime, G.hecke _ (by rwa [lev, pl_pick_eq_self]) ⟨_, a.1⟩ a, ← Matrix.reverse_charpoly, Polynomial.coeff_reverse,
        Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Polynomial.revAt_le z.2.2, Nat.succ_sub_succ]
      push_cast [fac]
      exact bel.hecke z.1 h (pick z.1) g (le a.1) (congrArg (·.asIdeal) (pl_pick_eq_self z.1).symm) b z.2)
    (k := F'.d * (n + 2).choose 2 - 1) fun i h => abs i (by omega)
  have kill := st.killedAt κ su eq δ₁ ι₁ hι
  rw [cd] at kill
  have z := sees t _ (fun a h w k => (fix a h w k).elim fun v e => e ▸ fx v) kill
  have ev := t.map_eval ((G.φ.comp G.π).comp G.R.val.toRingHom) (c := id) (h := G.θ) (c' := fun y => G.φ (G.π y))
    (h' := fun w i => G.φ (G.π (G.θ w i))) (fun _ => rfl) fun _ _ _ _ => rfl
  simp only [f.map_mul _ (j _), fj, G.φ.map_mul, Terms.eval, mul_assoc, List.sum_map_mul_left] at z
  rw [ey, map_pow] at ev
  refine mul_ne_zero ?_ (ev.symm.trans_ne (pow_ne_zero _ ((map_ne_zero_iff _ (G.injective.comp Subtype.val_injective)).2 ne))) z
  simp only [RingHom.map_pow, RingHom.map_mul, map_natCast, map_prod, disc, RingHom.map_sub, fχ]
  exact pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 m0.ne') (Finset.prod_ne_zero_iff.2 fun w _ =>
    Finset.prod_ne_zero_iff.2 fun i hi e => (Finset.mem_offDiag.1 hi).2.2 ((dp w).2.1 (sub_eq_zero.1 e))))
end ArtinAllFields.Top
