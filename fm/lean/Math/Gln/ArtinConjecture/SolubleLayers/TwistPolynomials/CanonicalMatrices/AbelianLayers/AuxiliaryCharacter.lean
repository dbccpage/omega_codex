import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.Characters
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.FieldsChebotarev
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.GrunwaldWang
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.AnticyclotomicLayers
namespace ArtinSoluble.G.Can.Exp
open R
variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p}

theorem exists_aux (C : Ctx D) (M : D.Layer) (P : Finset D.Probe) (hP : ∀ q ∈ P, q.w.Split D.K D.Kω) (n : ℕ) :
    ∃ (Y : D.Layer) (y : Y.Gal →* C.Oˣ) (τ : D.GK), Y.IsAnticyclotomic₂ ∧ ↑τ ∈ M.U ∧ IsPrimitiveRoot (y (Y.toGal τ)) (p ^ n) ∧
      (∀ g, y g ^ p ^ n = 1) ∧ (∀ q ∈ P, q.w.Split D.K Y.U) ∧ ∀ L, M ≤ L → L.Abelian → L.Safe → (L ⊓ Y).Safe := by
  obtain ⟨T, hT, sT, -⟩ := Fld.exists_level (PlaceDescent.bdd_range fun q : P => q.1.w)
  obtain ⟨v, ov, -, gd, out, ev, hI, -⟩ := D.plenty_good.exists_prime le_rfl (hT.mono le_top).1 (one_mem _) M.U
  have np : ∀ g : 𝔾 p, g • v.w ∉ pPlaces p := fun g h => out g (hT.2 h)
  obtain ⟨T', hT', sT', -⟩ := Fld.exists_level (PlaceDescent.bdd_union hT.finite (PlaceDescent.bdd_range fun _ : Unit => v.w))
  obtain ⟨Z, a, fu, ha, a0, a1⟩ := D.plenty_good.grunwaldWang_ramified (Z := v.w.prime D.Kc) (hT'.mono le_top) n
    (by rintro g hg _ ⟨k, hk, rfl⟩; exact ⟨g * k, mul_mem hg hk, mul_smul _ _ _⟩)
    (by rintro _ ⟨g, -, rfl⟩; exact hT'.stable g trivial _ (sT' (.inr ⟨(), rfl⟩)))
    (by
      rintro _ ⟨g, hg, rfl⟩
      have nm := IsLayer.conj_mem (D := D) (.inl rfl)
      refine ⟨D.plenty_good.smul g hg _ gd, by simpa using ov.moving, .inr (((ov.isFrob.conj (g := g) (L := D.K.toSubgroup)
        fun x => ⟨fun h => by simpa [mul_assoc] using nm _ (inv_mem hg) _ h, nm g hg x⟩).isDeep_iff (np g)).2 (by simp [ev]))⟩)
  obtain ⟨τ, hτ, aτ⟩ := a1 _ ⟨1, one_mem _, rfl⟩
  let ν : D.GK →ₜ* Multiplicative (ZMod (p ^ n)) := ⟨.mk' (fun g => .ofAdd (a g)) ha.map_mul, ha.continuous⟩
  obtain ⟨Y, an, hY⟩ := LayerTower.exists_layer rfl ν (fun g => ha.conj g _ rfl) fun w _ hw => ha.unram w (by
    rintro (⟨g, hg, rfl⟩ | h)
    exacts [hw (D.plenty_good.smul g hg _ gd), hw (fu.mem w h)])
  have gen : ∀ g, ν g = ν τ ^ (a g).val := fun g => show a g = (a g).val • a τ by simp [aτ]
  have pr : IsPrimitiveRoot (ν τ) (p ^ n) := IsPrimitiveRoot.iff_orderOf.2 ((congrArg addOrderOf aτ).trans (ZMod.addOrderOf_one _))
  let e : Multiplicative (ZMod (p ^ n)) ≃* rootsOfUnity (p ^ n) C.O :=
    mulEquivOfCyclicCardEq ((Nat.card_zmod _).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity _ _).symm)
  refine ⟨Y, ((Subgroup.subtype _).comp e.toMonoidHom).comp (QuotientGroup.lift Y.sub ν.toMonoidHom fun g h => ((hY g).1 h).2),
    τ, an, hI 1 hτ, pr.map_of_injective (f := (Subgroup.subtype _).comp e.toMonoidHom) (Subtype.val_injective.comp e.injective),
    fun g => (e _).2, fun q hq g hg => (hY ⟨g, hg.2⟩).2 ⟨hP q hq hg, a0 q.w ⟨sT' (.inl (sT ⟨⟨q, hq⟩, rfl⟩)),
      fun ⟨k, _, hk⟩ => out k (sT ⟨⟨q, hq⟩, hk.symm⟩)⟩ _ hg.1⟩, fun L le ab sf => (ab.inf an.abelian).safe_iff.2 fun g hg => ?_⟩
  obtain ⟨l, hl, -, el⟩ := sf g hg
  let l' : D.GK := ⟨l, L.le_K hl⟩
  have h1 : ↑(l' / τ ^ (a l').val) ∈ L.U := div_mem hl (pow_mem (le (hI 1 hτ)) _)
  exact ⟨_, ⟨h1, (hY _).2 ⟨L.le_Kω h1, by rw [map_div, map_pow, ← gen, div_self']⟩⟩,
    by simp [l', el, Place.eps_eq_one_of_mem_I (np 1) hτ]⟩

theorem exists_probes_card_ge_splits_union {M : D.Layer} (ab : M.Abelian) (P : Finset D.Probe) (n : ℕ) :
    ∃ Q₀, M.Splits Q₀ ∧ n ≤ Q₀.card ∧ ∀ L Q, M ≤ L → Q ⊆ P → L.Splits Q → L.Splits (Q ∪ Q₀) := by
  obtain ⟨z, inj, hz⟩ := Fld.exists_family (fun q : D.Probe => q.w) (P := fun q => q.w.Split D.K M.U) (fun F hF => by
    obtain ⟨q, h1, h2, h3, -⟩ := Fld.exists_new_probe_cl_eq_one (D := D) (L := M.U) ⟨fun _ h => D.setting_le_conjugationFixedField (M.le_K h), M.conj_mem⟩ M.le_K M.N_le
      ((ab.exists_rot (-1)).imp fun _ h => ⟨h.1, M.le_Kω h.1, h.2.1⟩) hF
    exact ⟨q, h1, q.isDeep.isFrob.D_le M.U.isClosed (inf_le_left.trans h2) h3⟩) (PlaceDescent.bdd_range fun q : P => q.1.w) (Fin n)
  have key : ∀ L Q, M ≤ L → Q ⊆ P → L.Splits Q → L.Splits (Q ∪ Finset.univ.image z) := fun L Q le hP hQ => by
    constructor <;> simp only [Finset.mem_union, Finset.mem_image]
    · rintro q (hq | ⟨i, -, rfl⟩) q' (hq' | ⟨j, -, rfl⟩) h
      exacts [hQ.distinct q hq q' hq' h, ((hz j).1 _ ⟨⟨q, hP hq⟩, rfl⟩ (PlaceDescent.pchar h).symm).elim,
        ((hz i).1 _ ⟨⟨q', hP hq'⟩, rfl⟩ (PlaceDescent.pchar h)).elim, congrArg z (inj _ _ (PlaceDescent.pchar h).symm)]
    · rintro q (hq | ⟨i, -, rfl⟩)
      exacts [hQ.split q hq, fun g hg => le ((hz i).2 hg)]
  exact ⟨_, by simpa using key M ∅ le_rfl (by simp) ⟨by simp, by simp⟩,
    by rw [Finset.card_image_of_injective _ fun i j e => inj i j (by rw [e])]; simp, key⟩

end ArtinSoluble.G.Can.Exp
