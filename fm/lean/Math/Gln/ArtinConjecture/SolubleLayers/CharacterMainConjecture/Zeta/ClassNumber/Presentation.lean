import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Embeddings
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.RayClassCharacters
noncomputable section
namespace ArtinSoluble.C.Zeta.TateFactorsClassNumber
open Z Filter Topology Function
open PadicHodge (Γ Qp)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {T : Set (Place p)} {T' : ℕ → Set QPlace}
  {F : ℕ → IntermediateField ℚ Qb} [∀ m, NumberField (F m)] (hF : IsFieldSeq K.toSubgroup fun m => grp (F m))
variable {V I X : Type} [Fintype V] [Fintype I] [Finite X] {g : V → ℕ → GQ} {v : I → ℕ → QPlace}

variable (B K g) in
abbrev LocalUnitsProduct : Type := ∀ a, units (CompletionGaloisGroup B K (g a))

variable (B K g) in
def lm (x : ∀ m, (F m)ˣ) : LocalUnitsProduct B K g := fun _ => Classical.epsilon (TendsToLocalUnit x)

def sq (u : LocalUnitsProduct B K g) (a : V) : ∀ m, (F m)ˣ := (exists_tn' hF (u a)).choose
theorem tendsToLocalUnit_sequence (u : LocalUnitsProduct B K g) (a : V) : TendsToLocalUnit (sq hF u a) (u a) := (exists_tn' hF (u a)).choose_spec

def SemilocalArtinSymbol (u : LocalUnitsProduct B K g) : K.toSubgroup := (Finset.univ.toList.map fun a => up (sy hF (wq B (g a)) (sq hF u a))).prod

theorem map_artin_eq_prod {A : Type} [CommGroup A] [TopologicalSpace A] (f : K.toSubgroup →ₜ* A) (u : LocalUnitsProduct B K g) :
    f (SemilocalArtinSymbol hF u) = ∏ a, f (up (sy hF (wq B (g a)) (sq hF u a))) := by
  rw [SemilocalArtinSymbol, map_list_prod, List.map_map, Finset.prod_map_toList]; rfl

variable (B F g v) in
abbrev auxiliaryObject₂ (m : ℕ) (i : V ⊕ I) : Pl (F m) := pl (F m) (Sum.elim (fun a => wq B (g a)) v i m)

variable (F v) in
abbrev PlaceRange (m : ℕ) : Set (Pl (F m)) := .range fun i => pl (F m) (v i m)

theorem place_notMem_of_injective {m} (h : Injective (auxiliaryObject₂ B F g v m)) (a) : pl (F m) (wq B (g a) m) ∉ PlaceRange F v m :=
  fun ⟨i, e⟩ => nomatch @h (.inr i) (.inl a) e

theorem eventually_mod {c : ℕ → ℤ} (n) : ∀ᶠ m in NatHyperfilter, (c m : ZMod (p ^ n)) = (ulim fun m => (c m : ℤ_[p])).toZModPow n := by
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_ultralimit fun m => (c m : ℤ_[p])) ((p : ℝ) ^ (-n : ℤ))
    (zpow_pos (mod_cast (Fact.out : p.Prime).pos) _)] with m h
  have := h.le
  rwa [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.sub_mem_ker_iff, map_intCast] at this

local notation "Zn" n:max => Multiplicative (ZMod (p ^ n))

theorem exists_presentation_characters (hT : IsPrimeSet K T) (hT' : IsSetSeq T T') (cx : ∀ᶠ m in NatHyperfilter, NumberField.IsTotallyComplex (F m))
    (inj : ∀ᶠ m in NatHyperfilter, Injective (auxiliaryObject₂ B F g v m)) (onto : ∀ᶠ m in NatHyperfilter, .range (auxiliaryObject₂ B F g v m) = pl (F m) '' T' m)
    (y : X → ∀ m, (F m)ˣ) (hy : ∀ᶠ m in NatHyperfilter, Subgroup.closure (.range (y · m)) = UnitsAt (PlaceRange F v m)ᶜ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (δ : J → K.toSubgroup) (x : J → ∀ m, (F m)ˣ) (M : ℕ → Matrix J J ℤ),
      (∀ᶠ m in NatHyperfilter, ∃ h, ¬ p ∣ h ∧ (M m).det.natAbs * h = classNo (PlaceRange F v m)) ∧
      (∀ (n : ℕ) (f : K.toSubgroup →ₜ* Zn n), UnrOut T f → (∀ j, f (δ j) = 1) → f = 1) ∧
      ∀ (n : ℕ) (β : LocalUnitsProduct B K g → Zn n) (c : J → Zn n) (l : ∀ i, DD K (v i) →ₜ* Zn n),
        (∃ f : K.toSubgroup →ₜ* Zn n, UnrOut T f ∧ (∀ u, f (SemilocalArtinSymbol hF u) = β u) ∧ (∀ j, f (δ j) = c j) ∧ ∀ i a, l i a = f (up a)) ↔
        ∃ b : LocalUnitsProduct B K g →* Zn n, b = β ∧ (∀ k, b (lm B K g (y k)) * ∏ i, l i (sy hF _ (y k)) = 1) ∧
          ∀ j, (b (lm B K g (x j)) * ∏ i, l i (sy hF _ (x j))).toAdd +
            ∑ j', (ulim fun m => (M m j j' : ℤ_[p])).toZModPow n * (c j').toAdd = 0 := by
  classical
  obtain ⟨J, _, q, qT, gen⟩ := exists_primes hF hT
  let Q m j := pl (F m) (q j m)
  choose M x hx using fun m => exists_rels (PlaceRange F v m) (Q m)
  choose π hπ using fun j m => (HeckeSeries₂.ord_surj (Q m j) 1 : ∃ π : (F m)ˣ, ord (pl (F m) (q j m)) π = 1)
  replace hπ : ∀ j m, ord (pl (F m) (q j m)) (π j m) = 1 := hπ
  have out : ∀ᶠ m in NatHyperfilter, ∀ j, pl (F m) (q j m) ∉ pl (F m) '' T' m := eventually_all.2 fun j => by
    filter_upwards [(hT'.not_mem _).1 (qT j), hT'.isFinPl hF hT] with m a b ⟨w, hw, e⟩
    obtain ⟨s, hs, e⟩ := (place_eq_iff_exists_smul _).1 e
    exact a (e ▸ b.stable s hs w hw)
  have cop : ∀ᶠ m in NatHyperfilter, ¬ p ∣ rest (PlaceRange F v m) (Q m) := Ultrafilter.eventually_not.2 fun h => by
    obtain ⟨ρ, hρ⟩ := skolem.1 ((inj.and (onto.and h)).mono fun m h => exists_ray_ne h.1 h.2.1 h.2.2)
    obtain ⟨f, hu, e⟩ := exists_rayLim hF hT hT' (zmod_pow 1) ρ
    obtain rfl := gen 1 f hu fun j x => by obtain ⟨m, a, b⟩ := (hρ.and (e (q j) x)).exists; exact b.symm.trans (a.1 j _)
    obtain ⟨w, hw⟩ := skolem.1 (hρ.mono fun _ h => (place_surjective_of_field _).exists.1 h.2)
    obtain ⟨x, hx⟩ := skolem.1 hw
    obtain ⟨m, a, b⟩ := (hx.and (e w x)).exists
    exact a b
  have tn {z : ∀ m, (F m)ˣ} {c : ℕ → J → ℤ} (h : ∀ᶠ m in NatHyperfilter, IsRel (PlaceRange F v m) (Q m) (z m) (c m)) a : TendsToLocalUnit z (lm B K g z a) :=
    Classical.epsilon_spec (exists_tendsToLocalUnit hF (by
      filter_upwards [h, inj, onto, out] with m h inj onto out
      exact h.ord (place_notMem_of_injective inj a) fun j e => out j (onto.le ⟨.inl a, e.symm⟩)))
  have ry k : ∀ᶠ m in NatHyperfilter, IsRel (PlaceRange F v m) (Q m) (y k m) 0 := hy.mono fun m h => isRel_zero (h.le (Subgroup.subset_closure ⟨k, rfl⟩))
  have rx j : ∀ᶠ m in NatHyperfilter, IsRel (PlaceRange F v m) (Q m) (x m j) (M m j) := .of_forall fun m => (hx m).rel j
  have frob {n : ℕ} {f : K.toSubgroup →ₜ* Zn n} {ρ} (e : RayLim (T' := T') hF ρ f) j :
      ∀ᶠ m in NatHyperfilter, (ρ m).frob (pl (F m) (q j m)) = f (up (sy hF (q j) (π j))) := by
    filter_upwards [e (q j) (π j), out] with m e out
    rwa [(ρ m).unr _ (out j), hπ, zpow_one] at e
  refine ⟨J, inferInstance, inferInstance, fun j => up (sy hF (q j) (π j)), fun j m => x m j, M,
    cop.mono fun m h => ⟨_, h, (hx m).det⟩, fun n f hu h => gen n f hu fun j z => ?_, fun n β c l => ?_⟩
  · obtain ⟨ρ, e⟩ := exists_rays hF hT hT' cx hu
    obtain ⟨m, a, b, out⟩ := ((e (q j) z).and ((frob e j).and out)).exists
    rw [← a, (ρ m).unr _ (out j), b, h, one_zpow]
  have md (t : Zn n) j : t.toAdd + ∑ j', (ulim fun m => (M m j j' : ℤ_[p])).toZModPow n * (c j').toAdd = 0 ↔
      ∀ᶠ m in NatHyperfilter, t * ∏ j', c j' ^ M m j j' = 1 := by
    refine (eventually_const (f := NatHyperfilter.1)).symm.trans (eventually_congr ?_)
    filter_upwards [eventually_all.2 fun j' => eventually_mod (p := p) (c := (M · j j')) n] with m h
    rw [← Multiplicative.toAdd.injective.eq_iff]; simp [h]
  simp only [md]
  constructor
  · rintro ⟨f, hu, hb, hc, hl⟩
    obtain ⟨ρ, e⟩ := exists_rays hF hT hT' cx hu
    choose b eb using fun a => exists_unitChar (B := B) (g := g a) hF (f.comp up)
    replace eb : ∀ a x u, TendsToLocalUnit x u → f (up (sy hF (wq B (g a)) x)) = b a u := eb
    have key {z : ∀ m, (F m)ˣ} {k : ℕ → J → ℤ} (h : ∀ᶠ m in NatHyperfilter, IsRel (PlaceRange F v m) (Q m) (z m) (k m)) :
        ∀ᶠ m in NatHyperfilter, ((∏ a, b a (lm B K g z a)) * ∏ i, l i (sy hF _ z)) * ∏ j, c j ^ k m j = 1 := by
      filter_upwards [h, inj, onto, out, eventually_all.2 (frob e), eventually_all.2 fun a => e (wq B (g a)) z,
        eventually_all.2 fun i => e (v i) z] with m r inj onto out e1 e2 e3
      simpa only [Fintype.prod_sum_type, auxiliaryObject₂, Sum.elim_inl, Sum.elim_inr, e1, e2, e3, hc, hl, eb _ _ _ (tn h _)] using
        ray_rel (S := PlaceRange F v m) inj onto (fun _ ⟨i, e⟩ => onto.le ⟨.inr i, e⟩) out (ρ m) r
    exact ⟨∏ a, (b a).comp (Pi.evalMonoidHom _ a), funext fun u => by simp [← hb, map_artin_eq_prod, eb _ _ _ (tendsToLocalUnit_sequence hF u _)],
      fun k => by simpa using key (ry k), fun j => by simpa using key (rx j)⟩
  · rintro ⟨b, rfl, h1, h2⟩
    choose r sr er using fun a => smooth_seq hF (b.comp (MonoidHom.mulSingle (fun a => units (CompletionGaloisGroup B K (g a))) a))
    choose s ss es using fun i => loc_seq hF (l i)
    let R m : V ⊕ I → (F m)ˣ →* Zn n := Sum.elim (r · m) (s · m)
    have pr {z : V → ∀ m, (F m)ˣ} {u : LocalUnitsProduct B K g} (h : ∀ a, TendsToLocalUnit (z a) (u a)) : ∀ᶠ m in NatHyperfilter, ∏ a, r a m (z a m) = b u := by
      filter_upwards [eventually_all.2 fun a => er a _ _ (h a)] with m e
      simp only [e, MonoidHom.comp_apply, MonoidHom.mulSingle_apply, ← map_prod, Finset.univ_prod_mulSingle]
    have key {z} (h : ∀ a, TendsToLocalUnit z (lm B K g z a)) : ∀ᶠ m in NatHyperfilter, (∏ i, R m i) (z m) = b (lm B K g z) * ∏ i, l i (sy hF _ z) := by
      filter_upwards [pr h, eventually_all.2 fun i => es i z] with m e e'
      simp [R, e, e']
    have all : ∀ᶠ m in NatHyperfilter, ∀ z k, IsRel (PlaceRange F v m) (Q m) z k → (∏ i, R m i z) * ∏ j, c j ^ k j = 1 := by
      filter_upwards [hy, eventually_all.2 fun k => key (tn (ry k)), eventually_all.2 fun j => key (tn (rx j)), eventually_all.2 h2]
        with m hy e1 e2 h2 z k r
      obtain ⟨a, rfl, o⟩ := (hx m).gen z k r
      rw [← MonoidHom.finsetProd_apply]
      generalize ∏ i, R m i = φ at e1 e2
      have := (Subgroup.closure_le φ.ker).2 (Set.range_subset_iff.2 fun k => (e1 k).trans (h1 k)) (hy.ge o)
      simp only [MonoidHom.mem_ker, map_div, div_eq_one, map_prod, map_zpow, e2, eq_inv_of_mul_eq_one_left (h2 _)] at this
      rw [this, ← Multiplicative.toAdd.injective.eq_iff]
      simpa [neg_add_eq_zero, Finset.mul_sum, Finset.sum_mul, mul_assoc] using Finset.sum_comm
    have sm : ∀ᶠ m in NatHyperfilter, ∀ i, SmoothAt (auxiliaryObject₂ B F g v m i) (R m i) := eventually_all.2 (Sum.rec sr ss)
    obtain ⟨ρ, hρ⟩ := skolem.1 ((inj.and (onto.and (out.and (cop.and (sm.and all))))).mono fun m h =>
      exists_ray h.1 h.2.1 h.2.2.1 h.2.2.2.1 (R m) h.2.2.2.2.1 c h.2.2.2.2.2)
    obtain ⟨f, hu, e⟩ := exists_rayLim hF hT hT' (zmod_pow n) ρ
    refine ⟨f, hu, fun u => ?_, fun j => ?_, fun i => artinSymbol_hom_ext hF (l' := f.comp up) fun z => ?_⟩
    · obtain ⟨m, h, o, k⟩ := (hρ.and ((pr (tendsToLocalUnit_sequence hF u)).and (eventually_all.2 fun a =>
        (e (wq B (g a)) (sq hF u a)).and (tendsToLocalUnit_sequence hF u a).norm))).exists
      rw [map_artin_eq_prod, ← o]
      exact Finset.prod_congr rfl fun a _ => (k a).1.symm.trans (h.1 (.inl a) _ (.inr (norm_em_eq.1 (k a).2)))
    · obtain ⟨m, h, o⟩ := (hρ.and (e (q j) (π j))).exists
      rw [← o, h.2, hπ, zpow_one]
    · obtain ⟨m, h, o, k⟩ := (hρ.and ((e (v i) z).and (es i z))).exists
      exact ((h.1 (.inr i) _ (.inl ⟨i, rfl⟩)).trans k).symm.trans o

end ArtinSoluble.C.Zeta.TateFactorsClassNumber
