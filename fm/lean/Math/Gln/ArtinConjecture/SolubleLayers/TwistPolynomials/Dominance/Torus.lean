import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.DominantTwists
noncomputable section
namespace ArtinSoluble.G.CharacterDominance
open Iwasawa
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {C : Ctx D} {L L' : LimitField p} {v : Place p} {S W Q F : Set (Place p)} {g : 𝔾 p}
  {R : Subalgebra C.X.Λ C.O} {B T ι σ : Type} [CommRing B] [CommGroup T] [TopologicalSpace T] [IsFiniteZpModule p T] [IsMulTorsionFree T]
  {χ χ₀ ψ η : C.UnitValuedFunctions} {γ : 𝔾 p → T} {ρ θ : T →* C.Oˣ} {j : Iwasawa R T →+* C.O} {w : ι → Place p}
variable {anti : Prop}

theorem inert_c_smul (hL : IsFld D L) (h : Inert D L v) : Inert D L (D.c • v) := have ⟨g, hg, e⟩ := h; ⟨_, hL.conj_mem g hg, by simp [mul_smul, e]⟩

theorem Kind.mono {a S' W'} (k : Kind D L anti S W a) (s : S ⊆ S') (w : W' ⊆ W) : Kind D L anti S' W' a := ⟨k.1.mono s w, k.2⟩

variable (D L) in
structure IsTorus (anti : Prop) (S W : Set (Place p)) (γ : 𝔾 p → T) : Prop where
  hom : Hom L γ
  has : ∀ a, Kind D L anti S W a → Has L γ a
  unr : ∀ v ∉ S, Triv L γ v.I
  triv : ∀ v ∈ W, Triv L γ v.D
  anti : anti → ∀ g ∈ L, γ (D.c * g * D.c⁻¹) = (γ g)⁻¹

theorem exists_torus (hL : IsFld D L) (anti) (b : Bdd S) (W) : ∃ (T : Type) (_ : CommGroup T) (_ : TopologicalSpace T) (_ : IsFiniteZpModule p T) (_ : IsMulTorsionFree T)
    (γ : 𝔾 p → T), IsTorus D L anti S W γ := by
  obtain ⟨U, hU, sub⟩ := bdd_level b
  have := System.zpFinite (K := L) (hU _)
  choose f hf using fun a : {a // Kind D L anti S W a} => (a.2.1.toHom b).lift (S := U) fun v n => a.2.unr v fun m => n (sub m)
  let φ := MonoidHom.pi fun a => (f a).toMonoidHom
  have : IsClosed (φ.ker : Set (Cl L.toSubgroup U)) := isClosed_eq (continuous_pi fun a => (f a).continuous) continuous_const
  have k : Hom L fun g => (cl L.toSubgroup U g : _ ⧸ φ.ker) := hom_cl (T := Cl L.toSubgroup U ⧸ φ.ker) (hU ⊤).finite ⟨QuotientGroup.mk' φ.ker, QuotientGroup.continuous_mk⟩
  have z : ∀ g ∈ L, (∀ a, Kind D L anti S W a → a g = 0) → (cl L.toSubgroup U g : _ ⧸ φ.ker) = 1 := fun g l h =>
    (QuotientGroup.eq_one_iff _).2 (funext fun a => (hf a g l).trans (h a a.2))
  refine ⟨_ ⧸ φ.ker, _, _, inferInstance, (QuotientGroup.kerLift_injective φ).isMulTorsionFree _, _, k,
    fun a h => ⟨(Pi.evalMonoidHom _ (Subtype.mk a h)).comp (QuotientGroup.kerLift φ), hf ⟨a, h⟩⟩, fun v n g i l => z g l fun a h => h.unr v n g i l,
    fun v n g i l => z g l fun a h => h.triv v n g i l, fun an g l => eq_inv_of_mul_eq_one_left ((k.mul _ (hL.conj_mem g l) g l).symm.trans ?_)⟩
  exact z _ (mul_mem (hL.conj_mem g l) l) fun a h => by rw [h.mul _ (hL.conj_mem g l) g l, h.anti an g l, neg_add_cancel]

theorem char_cl (h : C.IsChar L χ) (b : Bdd F) : ∃ S, IsLevel L S ∧ F ⊆ S ∧ ∃ ρ : Cl L.toSubgroup S →* C.Oˣ, HasSmallValues ρ ∧ ∀ g ∈ L, ρ (cl L S g) = χ g := by
  obtain ⟨S, f, h⟩ := h
  obtain ⟨ρ, s, e⟩ := point_char h
  obtain ⟨U, hU, sub⟩ := bdd_level (bdd_union b h.level.finite)
  rw [Set.union_subset_iff] at sub
  exact ⟨U, hU _, sub.1, _, s.comp (Cl.map le_rfl sub.2).toMonoidHom, fun g l => (congrArg ρ (Cl.map_cl le_rfl sub.2 l)).trans ((e g l).trans (mul_one _))⟩

theorem twist_coords (h : C.IsTwist L χ) : ∃ (n : ℕ) (S : _) (q : Fin n → 𝔾 p → ℤ_[p]) (ρ : Multiplicative (Fin n → ℤ_[p]) →* C.Oˣ),
    Bdd S ∧ (∀ i, IsAdd L S ∅ (q i)) ∧ HasSmallValues ρ ∧ ∀ g ∈ L, ρ (.ofAdd (q · g)) = χ g := by
  obtain ⟨S₀, h0, tor⟩ := h.torus
  obtain ⟨S, hS, sub, ρ, sm, e⟩ := char_cl h.isChar h0.finite
  have := System.zpFinite hS
  obtain ⟨n, q, s, qs, fin⟩ := IsFiniteZpModule.exists_torus (Cl L.toSubgroup S)
  refine ⟨n, S, fun i g => (q (cl L S g)).toAdd i, ρ.comp s.toMonoidHom, hS.finite, fun i => ?_, sm.comp _, fun g l => ?_⟩
  · have k := hom_cl hS.finite ((IsFiniteZpModule.coord i).comp q)
    exact ⟨k.mul, k.cont.restrict, fun v n g m _ => by simp [cl_eq_one_of_mem_I n m], by simp⟩
  · change ρ (s (q (cl L S g))) = _
    obtain ⟨x, hx⟩ := toCl_surjective _ _ (s (q (cl L S g)) / cl L.toSubgroup S g)
    rw [← cl_coe] at hx
    rw [← e g l, ← div_eq_one, ← map_div, ← hx, e x x.2]
    refine tor x x.2 ?_
    rw [← System.map_cl sub]
    exact (Cl.map le_rfl sub).toMonoidHom.isOfFinOrder ((fin _).2 (by rw [hx, map_div, qs, div_self']))

theorem agree_of_through (hL : L ≤ D.K) (h : C.IsChar L χ) (h₀ : C.IsChar L χ₀) (t : C.Through L χ v) (t₀ : C.Through L χ₀ v) : ∀ g ∈ v.D, g ∈ L → χ g = χ₀ g := by
  simpa [mul_inv_eq_one] using (t₀.mul_iff hL (.inl (h.mul (h₀.zpow (-1))))).1 (by simpa using t)

theorem through_primes (hL : L ≤ D.K) (h : C.IsChar L χ) (t : ∀ i, C.Through L χ (w i)) : ∀ v ∈ primesOf L (Set.range w), C.Through L χ v := by
  rintro _ ⟨_, ⟨i, rfl⟩, g, hg, rfl⟩; exact (t i).smul hL (.inl h) hg

theorem kind_moves (anti) (hL : IsFld D L) (o : Aux.Onto L ℤ_[p] F Q) (hF : IsLevel ⊤ F) (q : IsCStablePrimeSet D L Q) (w : IsCStablePrimeSet D L W) (wF : W ⊆ F)
    (hv : v ∈ F) (nw : v ∉ W) (ni : ¬ Inert D L v) : ∃ a, Kind D L anti Q W a ∧ ∃ g ∈ v.D ⊓ L, a g ≠ 0 := by
  obtain ⟨f, f0, f1⟩ := v.exists_unramChar L
  obtain ⟨φ, hφ⟩ := v.exists_isFrob L
  obtain ⟨a, k, e, -⟩ := extend_kind anti hL o (hF.stable _ trivial) q le_rfl w wF hv nw ni f (.inr f0)
  exact ⟨a, k, φ, ⟨hφ.mem_D, hφ.mem⟩, by rw [e φ ⟨hφ.mem_D, hφ.mem⟩, f1 _ hφ]; simp⟩

theorem good_kind (anti) (hL : L ≤ D.K) (h : D.Good v) : ∃ a, Kind D L anti (pPlaces p) {x | x ∉ pPlaces p ∧ ¬ D.Good x} a ∧ ∃ g ∈ v.D ⊓ L, a g ≠ 0 := by
  classical
  obtain ⟨-, g, d, gK, ne⟩ := h
  obtain ⟨b, hb, ne⟩ := not_forall₂.1 (mt toTor_eq_one.2 ne)
  obtain ⟨a, e⟩ : ∃ a : 𝔾 p → ℤ_[p], ∀ g (hg : g ∈ D.K), a g = b ⟨g, hg⟩ := ⟨fun g => if hg : g ∈ D.K then b ⟨g, hg⟩ else 0, fun _ hg => dif_pos hg⟩
  have k : IsAdd D.K (pPlaces p) {x | x ∉ pPlaces p ∧ ¬ D.Good x} a :=
    ⟨fun g hg h hh => by rw [e g hg, e h hh, e _ (mul_mem hg hh), ← hb.map_mul]; rfl, hb.continuous.congr fun g => (e g g.2).symm,
      fun x n g i l => (e g l).trans (hb.unram x n _ i), fun x n g i l => (e g l).trans (toTor_eq_one.1 (by_contra fun c => n.2 ⟨n.1, g, i, l, c⟩) b hb)⟩
  obtain ⟨n, n0, hn⟩ := exists_pow_mem L g
  exact ⟨a, ⟨⟨fun g hg h hh => k.1 g (hL hg) h (hL hh), ((k.toHom (isLevel_pPlaces ⊤).finite).mono hL).cont.restrict, fun x n g i l => k.3 x n g i (hL l),
    fun x n g i l => k.4 x n g i (hL l)⟩, fun _ g l => by rw [e g (hL l), e _ (D.conj_mem_K D.c_mem_F (hL l))]; exact hb.conj _ _ rfl⟩,
    g ^ n, ⟨pow_mem d n, hn⟩, by simp [k.pow gK, n0, e g gK, ne]⟩

theorem master [Finite σ] (anti : Prop) (hL : IsFld D L) (hW : IsCStablePrimeSet D L W) (hS : IsCStablePrimeSet D L S) (h₀ : C.IsTwist L χ₀) {χ : σ → C.UnitValuedFunctions} (h : ∀ s, C.IsTwist L (χ s))
    (nd : ∀ s, C.Nondeg L (χ s)) (u : ∀ s, ∀ v ∉ S, ∀ g ∈ v.I, g ∈ L → χ s g = χ₀ g) (t : ∀ s, ∀ v ∈ W, ∀ g ∈ v.D, g ∈ L → χ s g = χ₀ g)
    (an : anti → C.Anti L χ₀ ∧ ∀ s, C.Anti L (χ s)) (hF : Bdd F) :
    ∃ Q, IsCStablePrimeSet D L Q ∧ (∀ v ∈ Q, v ∉ F ∧ v.IsDeep L ∧ D.Good v ∧ ∀ s, C.Moves L (χ s) v) ∧
      (∀ anti, ∀ v ∈ F, v ∉ W → ¬ Inert D L v → ∃ a, Kind D L anti Q W a ∧ ∃ g ∈ v.D ⊓ L, a g ≠ 0) ∧
      ∀ {T : Type} [CommGroup T] {γ : 𝔾 p → T}, (∀ a, Kind D L anti (S ∪ Q) W a → Has L γ a) → ∀ s, IsPointOfTwistFamily L γ χ₀ (χ s) := by
  choose n U q ρ bU hq sm e using fun s => twist_coords ((h s).mul (h₀.zpow (-1)))
  obtain ⟨G, hG, sub⟩ := bdd_level (bdd_union hF (bdd_union hW.finite (S' := ⋃ s, U s) (by rw [Bdd, Set.image_iUnion]; exact Set.finite_iUnion bU)))
  simp only [Set.union_subset_iff, Set.iUnion_subset_iff] at sub
  obtain ⟨Q, hQ, o, ax⟩ := exists_aux hL (fun s => ⟨(h s).1, nd s⟩) (hG ⊤)
  refine ⟨Q, hQ, fun v m => ⟨fun f => (ax v m).1 (sub.1 f), (ax v m).2⟩, fun _ v m => kind_moves _ hL o (hG ⊤) hQ hW sub.2.1 (sub.1 m), fun {T _ γ} has s => ?_⟩
  obtain ⟨N, hN : ∀ x, x ∈ N ↔ ρ s (.ofAdd x) = 1⟩ := IsFiniteZpModule.exists_submodule (ContinuousMonoidHom.id _) _ (sm s).isClosed
  have mem : ∀ g ∈ L, χ s g = χ₀ g → (q s · g) ∈ N := fun g l eq => by simp [hN, e s g l, eq]
  obtain ⟨a, ha, da⟩ := correct N o (hG _).1 hS.stable hW.stable sub.2.1 (fun i => (hq s i).mono (sub.2.2 s) le_rfl)
    (fun v n g m => mem g m.2 (u s v n g m.1 m.2)) fun v n g m => mem g m.2 (t s v n g m.1 m.2)
  obtain ⟨b, hb, db⟩ := correct_anti N anti hL (cSet_union hS hQ) hW.cStable ha fun c g l => (N.sub_mem_iff_right (mem _ (mul_mem l (hL.conj_mem g l)) (by
    rw [(h s).1.map_mul g l _ (hL.conj_mem g l), h₀.1.map_mul g l _ (hL.conj_mem g l), (an c).1 g l, (an c).2 s g l, mul_inv_cancel, mul_inv_cancel]))).1 (da _)
  choose l hl using fun i => has _ (hb i)
  refine ⟨_, (sm s).comp (MonoidHom.mk' (fun t => .ofAdd fun i => (l i t).toAdd) fun _ _ => by simp only [map_mul]; rfl), fun g m => ?_⟩
  have := N.add_mem (da g) (db g m)
  rw [sub_add_sub_cancel, hN, ofAdd_sub, map_div, div_eq_one, e s g m] at this
  simp [hl _ g m, ← this]

end ArtinSoluble.G.CharacterDominance
