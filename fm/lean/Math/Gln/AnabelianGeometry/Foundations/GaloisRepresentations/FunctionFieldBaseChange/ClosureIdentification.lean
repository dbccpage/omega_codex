import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement
import Gln.AnabelianGeometry.Foundations.FieldTheory.Derivations.Integrality
import Gln.AnabelianGeometry.Foundations.LFunctions.RankOneTwists.Main
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.ClosureIdentification
open HE HR FunctionFieldLanglands CommonElement ProductFormulaTraceTheory.LocalFrobenius
variable {K K' : Type} [Field K] [Field K']
structure Tr (K' : Type) [Field K'] (H : Subgroup (GK K)) where
  j : Cl K' ≃+* Cl K
  i : GK K' ≃* H
  c : Continuous i
  e : ∀ g x, j (g x) = (i g).1 (j x)
variable {H : Subgroup (GK K)} (T : Tr K' H)
def Tr.cm (s : ProductFormulaTraceTheory.ClosureValuationSubring K) : ProductFormulaTraceTheory.ClosureValuationSubring K' := s.comap T.j.toRingHom
theorem Tr.mem (s x) : x ∈ T.cm s ↔ T.j x ∈ s := Iff.rfl
theorem Tr.val (s x) : (T.cm s).valuation x < 1 ↔ s.valuation (T.j x) < 1 := comap_valuation_lt_one_iff_map _ s x
theorem Tr.surj (u) : ∃ s, T.cm s = u := ⟨u.comap T.j.symm.toRingHom, by ext x; simp [T.mem]⟩
theorem Tr.inj {s s'} (h : T.cm s = T.cm s') : s = s' := by
  ext x; obtain ⟨x, rfl⟩ := T.j.surjective x; rw [← T.mem, h, T.mem]
theorem Tr.nt {s} (h : s ≠ ⊤) : T.cm s ≠ ⊤ := fun e => h (T.inj (s' := ⊤) e)
theorem Tr.fr (p g s n) : Fr p g (T.cm s) n ↔ Fr p (T.i g).1 s n := by
  simp only [Fr, T.j.surjective.forall, T.mem, T.val, map_sub, map_pow, T.e]
theorem Tr.inert (g s) : InertAt g (T.cm s) ↔ InertAt (T.i g).1 s := by
  simp only [InertAt, T.j.surjective.forall, T.mem, T.val, map_sub, T.e]
theorem Tr.act (g s) : T.cm (act (T.i g).1 s) = act g (T.cm s) := by
  ext x; simp only [T.mem, ValuationActionOrbits.mem_act, T.e, map_inv, Subgroup.coe_inv]
theorem Tr.ex {g} (h : g ∈ H) : ∃ g', (T.i g').1 = g := ⟨T.i.symm ⟨g, h⟩, by simp⟩
theorem Tr.pos (g) : Pos g ↔ Pos (T.i g).1 := by
  have c : ∀ p : ℕ, (p : K') = 0 ↔ (p : K) = 0 := fun p => by
    rw [← map_eq_zero (algebraMap K' (Cl K')), ← map_eq_zero (algebraMap K (Cl K)), map_natCast, map_natCast, ← map_eq_zero T.j, map_natCast]
  have o : ∀ x, IsOfFinOrder (T.j x) ↔ IsOfFinOrder x := fun x => T.j.toMulEquiv.injective.isOfFinOrder_iff (f := T.j.toMulEquiv.toMonoidHom)
  simp only [Pos, T.j.surjective.forall, c, o, ← T.e, ← map_pow, T.j.injective.eq_iff]
theorem Tr.cj (s s') : below (T.cm s) = below (T.cm s') ↔ ∃ g ∈ H, HE.act g s = s' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := InfinitelyManyPlacesLemmas.conj _ _ h
    exact ⟨_, (T.i g).2, T.inj (by rw [T.act, hg])⟩
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨g, rfl⟩ := T.ex hg
    rw [T.act, below_act]
theorem Tr.fin {p : ℕ} (E : LocalFrobeniusFacts p K) (h : ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ H) {Z : ValuationSubringSet K} (hZ : Z.Finite) : {W | ∃ s, below s ∈ Z ∧ below (T.cm s) = W}.Finite := by
  refine (((fin_r E h hZ).image fun o => below (T.cm o.out)).insert (below (T.cm ⊤))).subset ?_
  rintro _ ⟨s, hs, rfl⟩
  by_cases e : s = ⊤
  · exact Or.inl (by rw [e])
  obtain ⟨g, hg, q⟩ := (mk_eq (ProductFormulaTraceTheory.LocalFrobenius.mk H s)).1 rfl
  exact Or.inr ⟨ProductFormulaTraceTheory.LocalFrobenius.mk H s, ⟨q ▸ act_ne g e, by rwa [← q, below_act]⟩, ((T.cj _ _).2 ⟨g, hg, q⟩).symm⟩
theorem Tr.up (W : ValuationSubring K') : ∃ o : ProductFormulaTraceTheory.PlaceOrbitQuotient H, below (T.cm o.out) = W := by
  obtain ⟨u, rfl⟩ := ProductFormulaTraceTheory.RankOneTwistsMain.up1 W
  obtain ⟨s, rfl⟩ := T.surj u
  exact ⟨ProductFormulaTraceTheory.LocalFrobenius.mk H s, ((T.cj _ _).2 ((mk_eq _).1 rfl)).symm⟩
theorem Tr.degree_eq_and_exists_frobenius {p r : ℕ} [Fact p.Prime] {ka : Type} [Field ka] [Finite ka] [Algebra ka K'] [CharP K p] [CharP (Cl K) p] [CharP K' p] [CharP (Cl K') p]
    (hK : B.IsFunField ka K') (hr : Nat.card ka = p ^ r) (x : P ka K') (s) (e : below (T.cm s) = x.1) :
    ProductFormulaTraceTheory.dg p H s = r * x.deg ∧ ∃ g, (T.i g).1 = ProductFormulaTraceTheory.fr p H s ∧ FrobAt g (T.cm s) := by
  obtain ⟨⟨g, b1⟩, b2, b3⟩ := exists_frobenius_min_degree hK hr x _ (fun t => x.2.2 (by rw [← e, t]; rfl)) e
  rw [T.fr] at b1
  obtain ⟨-, d1, d2⟩ := InertiaSubgroupAtPlace.frobeniusDegree_spec H s ⟨_, _, (T.i g).2, b1⟩
  obtain ⟨f, hf⟩ := T.ex d1
  have d3 := (T.fr p f s _).2 (hf.symm ▸ d2)
  have d : ProductFormulaTraceTheory.dg p H s = r * x.deg := le_antisymm (InertiaSubgroupAtPlace.frobeniusDegree_le H s (T.i g).2 b1) (b2 _ _ d3)
  exact ⟨d, f, hf, b3 f (d ▸ d3)⟩
def tid (K : Type) [Field K] : Tr K (⊤ : Subgroup (GK K)) := ⟨RingEquiv.refl _, Subgroup.topEquiv.symm, continuous_id.subtype_mk _, fun _ _ => rfl⟩
variable {l : ℕ} [Fact l.Prime] {r : ℕ}
def res (σ : Gal K l r) (φ : GK K' →* GK K) (c : Continuous φ) : Gal K' l r := ⟨σ.ρ.comp φ, σ.cont.comp c, σ.fin.imp fun _ h => ⟨h.1, fun _ => h.2 _⟩⟩
theorem pw (H : Subgroup (GK K)) (h : ProductFormulaTraceTheory.IsOpenGaloisSubgroup₂ H) (z : GK K) : ∃ m, 1 ≤ m ∧ z ^ m ∈ H := by
  have := fi h
  obtain ⟨n, a, -, b⟩ := H.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero z
  exact ⟨n, a, b⟩
theorem Tr.bc {p a a' f : ℕ} [Fact p.Prime] {ka ka' : Type} [Field ka] [Finite ka] [Algebra ka K] [Field ka'] [Finite ka'] [Algebra ka' K'] [CharP K p] [CharP (Cl K) p]
    (hK : B.IsFunField ka K) (hK' : B.IsFunField ka' K') (ha : Nat.card ka = p ^ a) (a1 : 1 ≤ a') (ha' : Nat.card ka' = p ^ a') (σ : Gal K l r) (V : P ka K) (W : P ka' K')
    (hb : ∀ s, below (T.cm s) = W.1 → below s = V.1) (hf : a' * W.deg = a * V.deg * f) {A} (h : σ.HasFrobeniusRootsAt V A) :
    (res σ (H.subtype.comp T.i.toMonoidHom) (continuous_subtype_val.comp T.c)).HasFrobeniusRootsAt W (A.map (· ^ f)) := by
  refine ⟨fun u hu g hg => ?_, fun u hu g hg => ?_⟩ <;> obtain ⟨s, rfl⟩ := T.surj u
  · exact h.1 s (hb s hu) _ ((T.inert g s).1 hg)
  · rw [frob_iff hK' a1 ha' W hu, T.fr, hf] at hg
    obtain ⟨⟨φ, b1⟩, -, b3⟩ := exists_frobenius_min_degree hK ha V s (fun t => V.2.2 (by rw [← hb s hu, t]; rfl)) (hb s hu)
    have := FrobeniusCongruenceExponent.cg_div (FrobeniusCongruenceExponent.cg_of_fr hg) (FrobeniusCongruenceExponent.cg_pow (FrobeniusCongruenceExponent.cg_of_fr b1) f) le_rfl
    rw [Nat.sub_self, FrobeniusCongruenceExponent.cg_zero_iff] at this
    have e := h.1 s (hb s hu) _ this
    rw [map_mul, map_inv, mul_inv_eq_one] at e
    rw [← h.2 s (hb s hu) φ (b3 φ b1), ← LocalSystemEquidistribution.RealPushforwardRoots.roots_pow, ← Units.val_pow_eq_pow_val, ← map_pow, inv_pow, map_inv, map_inv, ← e]
    rfl
end PadicSections.G.PurityGeneralLinear.ClosureIdentification
