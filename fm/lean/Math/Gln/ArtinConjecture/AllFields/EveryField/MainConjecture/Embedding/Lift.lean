import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Embedding.GrunwaldWang
noncomputable section
namespace ArtinAllFields.EF.MC.CentralEmbeddingProblem
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual Function Gal
open BaseChange₃.UnitsAndCharacters (PP tr mu isDual)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T V : F.Lev} {w : Place p} {G H : Type} [Group G] [Finite G] [Group H]

theorem exists_coords (hG : IsPGroup p G) {Z : Subgroup G} (cent : Z ≤ .center G) : ∃ (ι : Type) (_ : Fintype ι) (N : ι → ℕ) (_ : ∀ i, PP p (N i))
    (e : (∀ i, ZMod (N i)) → G), Injective e ∧ (∀ a b, e (a + b) = e a * e b) ∧ (∀ a, e a ∈ Z) ∧ ∀ z ∈ Z, ∃ a, e a = z := by
  let _ : CommGroup Z := { (inferInstance : Group Z) with mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.1 (cent b.2) a) }
  obtain ⟨ι, _, N, hN, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite Z
  refine ⟨ι, ‹_›, N, fun i => ⟨hp.out, ?_⟩, fun a => (e.symm fun i => .ofAdd (a i)).1, fun a b h => e.symm.injective (Subtype.ext h),
    fun a b => congrArg Subtype.val (map_mul e.symm _ _), fun _ => Subtype.prop _, fun z h => ⟨fun i => (e ⟨z, h⟩ i).toAdd, by simp⟩⟩
  have := NeZero.of_gt (hN i)
  simpa using (((hG.to_subgroup Z).of_equiv e).of_surjective (Pi.evalMonoidHom _ i) (surjective_eval i)).exists_card_eq

variable (hF : IsFixedField F.G) (hS : ∀ w ∈ S, w.IsFixed)
include hF hS

section
variable (hG : IsPGroup p G) {π : G →* H} (surj : Surjective π) (cent : π.ker ≤ .center G) {r : F.G →* H} (cont : IsLocallyConstant r)
  (unr : ∀ g ∈ inertiaOff F.G S.set, r g = 1) (l : ∀ v : S.primes, Dec v.1 →* G) (lc : ∀ v, IsLocallyConstant (l v)) (hl : ∀ v g, π (l v g) = r g)
include hG surj cent cont unr lc hl

theorem weak_lift : ∃ (T : F.Lev) (x : F.G →* G), Mod S T ∧ IsLocallyConstant x ∧ π.comp x = r ∧ (∀ g ∈ inertiaOff F.G T.set, x g = 1) ∧ ∀ v g, x g.1 = l v g := by
  obtain ⟨ι, _, N, _, e, inj, add, mem, onto⟩ := exists_coords hG cent
  choose s hs using surj
  have k (g : G) : ∃ a, s (π g) * e a = g := (onto ((s (π g))⁻¹ * g) (by simp [hs])).imp fun a h => by simp [h]
  choose lg k using k
  have key (a b α β) : s a * e α * (s b * e β) = s (a * b) * e (lg (s a * s b) + α + β) := by
    have := k (s a * s b)
    rw [map_mul, hs, hs] at this
    simp only [add, ← mul_assoc, this]
    rw [mul_assoc (s a) (s b), Subgroup.mem_center_iff.1 (cent (mem α)) (s b), ← mul_assoc]
  have sol (i) := solve hF hS (N := N i) (c := fun a b => -lg (s (r a) * s (r b)) i)
    ⟨(cont.comp_continuous continuous_fst).comp₂ (cont.comp_continuous continuous_snd) fun a b => -lg (s a * s b) i, fun a b c => by
      have := mul_assoc (s (r a) * e 0) (s (r b) * e 0) (s (r c) * e 0)
      simp only [key, add_zero, mul_assoc (r a), mul_right_inj] at this
      have := congrFun (inj this) i
      simp only [Pi.add_apply, map_mul] at this ⊢; linear_combination -this, fun j h a b => by simp [unr j h]⟩
  choose L L1 L2 using fun v => exists_ext (lc v)
  replace L2 (v : S.primes) (g : Dec v.1) : L v g = l v g := L2 v g
  choose T u hT c un d loc using fun i => sol i (fun v g => lg (L v g) i) fun v => ⟨(L1 v).comp₂ (L1 v) fun g _ => lg g i, fun a b ha hb => by
    lift a to Dec v.1 using ha
    lift b to Dec v.1 using hb
    have := key (π (l v a)) (π (l v b)) (lg (l v a)) (lg (l v b))
    rw [k, k, ← map_mul π] at this
    have := congrFun (inj (mul_left_cancel ((k _).trans this))) i
    simp only [← Subgroup.coe_mul, L2, hl, map_mul, Pi.add_apply] at this ⊢; linear_combination this⟩
  obtain ⟨V, hV, le⟩ := exists_ge hS hT
  let x : F.G →* G := .mk' (fun g => s (r g) * e (u · g)) fun a b => by
    rw [key, map_mul]; congr 2; funext i
    simp only [Pi.add_apply]; linear_combination d i a b
  refine ⟨V, x, hV, (cont.comp s).mul (((IsLocallyConstant.iff_continuous _).2 (continuous_pi fun i => (c i).continuous)).comp e), MonoidHom.ext fun g => ?_, fun g h => ?_, fun v g => ?_⟩
  · simpa [x, hs] using mem _
  · rw [← x.map_one]; simp only [x, MonoidHom.mk'_apply, unr g (off hV.le h), r.map_one, fun i => un i g (off (le i) h)]
  · simp only [x, MonoidHom.mk'_apply, fun i => loc i v g g.2, L2, ← hl, k]

theorem exists_lift : ∃ (T : F.Lev) (x : F.G →* G), Mod S T ∧ IsLocallyConstant x ∧ π.comp x = r ∧ (∀ g ∈ inertiaOff F.G T.set, x g = 1) ∧
    (∀ v g, x g.1 = l v g) ∧ (π.ker : Set G) ⊆ x '' inertiaOff F.G S.set := by
  generalize e : (π.ker : Set G) = Z
  replace e := e.ge
  induction Z, Z.toFinite using Set.Finite.induction_on with
  | empty => simpa only [Set.empty_subset, and_true] using weak_lift hF hS hG surj cent cont unr l lc hl
  | @insert a Z _ _ ih =>
  obtain ⟨ha, e⟩ := Set.insert_subset_iff.1 e
  obtain ⟨T, x, hT, c, rfl, un, loc, sub⟩ := ih e
  obtain ⟨n, hn⟩ := hG a
  replace hn : a ^ p ^ (n + 1) = 1 := by rw [pow_succ, pow_mul, hn, one_pow]
  obtain ⟨V, hV, χ, hχ, z, j, hj, one⟩ := exists_new hF hT.fixed (p ^ (n + 1)) (dvd_pow_self p n.succ_ne_zero)
  refine ⟨V, .mk' (fun g => x g * a ^ (χ g).val) fun g h => ?_, ⟨hT.le.trans hV.le, hV.fixed⟩, c.mul ((homs_const hχ).comp (a ^ ·.val)),
    MonoidHom.ext fun g => by simp [show π a = 1 from ha], fun g h => by simp [un g (off hV.le h), homs_unr hχ h],
    fun v g => by simp [z _ (hT.le (S.mem_primes.1 v.2)) g g.2, loc], Set.insert_subset ⟨j, off hT.le hj, ?_⟩ fun b h => ?_⟩
  · rw [hχ.1, ZMod.val_add, ← pow_eq_pow_mod _ hn, pow_add a, map_mul]
    exact Commute.mul_mul_mul_comm (.pow_right (Subgroup.mem_center_iff.1 (cent ha) _) _) _ _
  · simp [un j hj, one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod _ hn]
  obtain ⟨g, ⟨w, hw, hg⟩, rfl⟩ := sub h
  by_cases m : w ∈ T
  · exact ⟨g, ⟨w, hw, hg⟩, by simp [z w m g (w.I_le_D hg)]⟩
  · exact ⟨1, ⟨w, hw, one_mem _⟩, by rw [map_one, un g ⟨w, m, hg⟩]⟩
end

theorem exists_class {N : Set (Place p)} (st : IsStable F.G N) (le : N ⊆ S.set) : ∃ T, Mod S T ∧ ∃ ψ ∈ T.homs (ZMod p),
    (∀ w ∈ N, ∃ g : F.G, ↑g ∈ w.I ∧ ψ g ≠ 0) ∧ (∀ w ∈ S.set \ N, ∀ g : F.G, ↑g ∈ w.D → ψ g = 0) ∧ ∃ g ∈ inertiaOff F.G S.set, ψ g ≠ 0 := by
  have k (w : Place p) : ∃ f ∈ Z1 (tr F p) w.D, (w ∈ N → ∃ g : F.G, ↑g ∈ w.I ∧ f g ≠ 0) ∧ (w ∉ N → f = 0) := by
    by_cases h : w ∈ N; swap; · exact ⟨0, zero_mem _, by simp [h]⟩
    obtain ⟨φ, hφ⟩ := w.exists_isFrob F.K
    lift φ to F.G using hφ.mem
    obtain ⟨f, hf, z, g, hg, ne⟩ := exists_killing w ![φ] le_self_add
    obtain ⟨u, u1, u2, u3⟩ := BaseChange₃.UnitsAndCharacters.exists_unr p hφ
    refine ⟨f, hf, fun _ => ?_, (absurd h ·)⟩
    by_contra! k
    exact ne ((BaseChange₃.UnitsAndCharacters.unr_ext hφ hf u1 k u2 u3 g hg).trans (mul_eq_zero_of_left (z 0) _))
  choose f hf ram z using k
  obtain ⟨T, hT, ψ, hψ, loc, j, hj, one⟩ := wang_new hF hS dvd_rfl fun v => hf v.1.place
  refine ⟨T, hT, ψ, hψ, fun w hw => ?_, fun w hw g hg => ?_, j, hj, one ▸ one_ne_zero⟩
  · obtain ⟨v, c, e⟩ := exists_prime (le hw)
    obtain ⟨g, hg, ne⟩ := ram v.1.place (e ▸ st _ c.2 w hw)
    exact ⟨c⁻¹ * g * c⁻¹⁻¹, by simpa [← e, Place.mem_I_smul] using hg, by rwa [homs_conj hψ, loc v g (Place.I_le_D _ hg)]⟩
  · obtain ⟨v, c, e⟩ := exists_prime hw.1
    rw [← homs_conj hψ c, loc v _ (e ▸ Place.conj_mem_D_smul.2 hg), z _ (e ▸ mt (st.smul_mem_iff c.2).1 hw.2)]; rfl

theorem exists_omega {ψ β} (hψ : ψ ∈ S.homs (ZMod p)) (hβ : β ∈ S.homs (ZMod p)) {F' : Fld E} (le : F' ≤ F) (ker : ∀ g : F.G, ↑g ∈ F'.G ↔ ψ g = 0) :
    ∃ (T : F'.Lev) (e : ℕ), Mod T T ∧ ∃ ω ∈ T.homs (ZMod (p ^ (e + 1))), ∀ (s : F.G) (g g' : F'.G), g'.1 = s.1⁻¹ * g * s →
      ω g' = ω g + p ^ e * (ψ s * β (Fld.res le g)).val := by
  have ev (v : S.primes) : ∀ᶠ e : ℕ in .atTop, ∃ g ∈ v.1.place.D ⊓ F.G, (1 - eps p g : ℤ_[p]) ∣ p ^ e := by
    have := mt (BaseChange₃.UnitsAndCharacters.isDeep_iff_dε (F := F)).2 fun h => h.1 (hS _ (S.mem_primes.1 v.2))
    simp only [BaseChange₃.UnitsAndCharacters.dε_eq_zero, not_forall] at this
    obtain ⟨g, hg, ne⟩ := this
    obtain ⟨e, he⟩ := IsDiscreteValuationRing.associated_pow_irreducible (x := (1 - eps p g : ℤ_[p])) (fun h => ne (Units.ext (sub_eq_zero.1 h).symm)) PadicInt.irreducible_p
    exact (Filter.eventually_ge_atTop e).mono fun _ h => ⟨g, ⟨hg, g.2⟩, he.dvd.trans (pow_dvd_pow _ h)⟩
  obtain ⟨e, he⟩ := (Filter.eventually_all.2 ev).exists
  obtain ⟨ι, hι⟩ : ∃ ι : ZMod p →+ ZMod (p ^ (e + 1)), ∀ a, ι a = p ^ e * a.val := ⟨.mk' (fun a => p ^ e * a.val) fun a b => by
    rw [← Nat.cast_pow, ← Nat.cast_mul, ZMod.val_add, ← Nat.mul_mod_mul_left, ← pow_succ, ZMod.natCast_mod, mul_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul], fun _ => rfl⟩
  have two {N} (ι : ZMod p →+ ZMod N) : Two S fun a b => ι (ψ a * β b) :=
    ⟨(((homs_const hψ).comp_continuous continuous_fst).mul ((homs_const hβ).comp_continuous continuous_snd)).comp ι,
      fun a b c => by simp only [← map_add, hψ.1, hβ.1]; congr 1; ring, fun j h a b => by simp [hψ.1, hβ.1, homs_unr hψ h, homs_unr hβ h]⟩
  have loc (v : S.primes) : ∃ u, Splits v.1.place (fun a b => ι (ψ a * β b)) u := by
    refine (trace_eq_zero_iff isDual.left.smooth (PP.tors _) ((two ι).mem v.1.place.D)).1 ?_
    obtain ⟨m, hm⟩ := Submodule.mkQ_surjective _ (Dual.trace (tr F p) v.1.place fun a b => ψ a * β b)
    obtain ⟨g, hg, c, hc⟩ := he v
    refine (trace_map (ρ' := tr F _) (PP.tors _) (PP.tors _) ι (fun _ _ _ => rfl) ((two (.id _)).mem _) hm.symm).trans
      ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨⟨g, hg.2⟩, c.toZModPow (e + 1) * m.val, hg.1, ?_⟩))
    have := congrArg (PadicInt.toZModPow (e + 1)) hc
    rw [map_pow, map_natCast, map_mul, map_sub, map_one] at this
    rw [hι, this, pmul_zmod, BaseChange₃.UnitsAndCharacters.tr_apply]; ring
  choose l hl using loc
  obtain ⟨T, u, hT, c, un, d, -⟩ := solve hF hS (two ι) l hl
  have m (g : F'.G) (b) : u (Fld.res le g * b) = u (Fld.res le g) + u b := by
    have := d (Fld.res le g) b
    rw [(ker _).1 g.2, zero_mul, map_zero] at this; linear_combination this
  refine ⟨T.above le, e, ⟨le_rfl, hT.fixed⟩, fun g => u (Fld.res le g), mem_homs.2 ⟨fun a b => m a (Fld.res le b), c.comp_continuous (Fld.res le).continuous,
    fun g h => (un (Fld.res le g) h).trans (by simpa using m 1 1)⟩, fun s g g' h => ?_⟩
  have h : Fld.res le g' = s⁻¹ * Fld.res le g * s⁻¹⁻¹ := by rw [inv_inv]; exact Subtype.ext h
  rw [← hι, ← homs_conj hβ s⁻¹, ← h, d, show s * Fld.res le g' = Fld.res le g * s by rw [h]; group, m]; ring

end ArtinAllFields.EF.MC.CentralEmbeddingProblem
