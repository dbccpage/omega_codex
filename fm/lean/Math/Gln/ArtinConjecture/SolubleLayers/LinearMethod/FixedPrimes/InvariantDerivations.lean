import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
namespace ArtinSoluble.L
open TrivSqZeroExt
variable {A : Type} [CommRing A]

def Der.re : DualNumber A →+* A := (fstHom A A A).toRingHom
@[simp] theorem Der.re_apply (x : DualNumber A) : re x = x.fst := rfl

theorem Der.char {G Λ : Type} [Group G] [CommRing Λ] (u : G →* A) (a : G →* Multiplicative Λ) (i : Λ →+* A) :
    ∃ χ : G →* (DualNumber A)ˣ, ∀ g, (χ g).1.fst = u g ∧ (χ g).1.snd = i (a g).toAdd * u g :=
  ⟨MonoidHom.toHomUnits ⟨⟨fun g => inl (u g) + inr (i (a g).toAdd * u g), by simp⟩, fun g h => TrivSqZeroExt.ext (by simp) (by simp; ring)⟩, by simp⟩

theorem Der.map {B : Type} [CommRing B] (j : B →+* A) : ∃ k : DualNumber B →+* DualNumber A, ∀ x, (k x).fst = j x.fst ∧ (k x).snd = j x.snd :=
  ⟨.mk' ⟨⟨fun x => inl (j x.fst) + inr (j x.snd), by simp⟩, fun _ _ => by ext <;> simp⟩ fun _ _ => by ext <;> simp, fun _ => ⟨add_zero _, zero_add _⟩⟩

variable (A) in
theorem Der.zp (p : ℕ) [Fact p.Prime] [PComplete p A] : Nonempty (ℤ_[p] →+* A) := by
  have : IsAdicComplete (.span {(p : A)}) A := by cases ‹PComplete p A›; assumption
  refine ⟨IsAdicComplete.liftRingHom (.span {(p : A)}) (fun n => (ZMod.castHom (ringChar.dvd (R := A ⧸ Ideal.span {(p : A)} ^ n) ?_) _).comp
    (PadicInt.toZModPow n)) fun {m n} le => ?_⟩
  · rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem, Nat.cast_pow]
    exact Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n
  · rw [← PadicInt.zmod_cast_comp_toZModPow m n le, ← RingHom.comp_assoc, ← RingHom.comp_assoc]
    exact congrArg (RingHom.comp · _) (RingHom.ext_zmod _ _)

def Der.ideal (J : Ideal A) : Ideal (DualNumber A) := J.map (algebraMap A _) ⊔ .span {DualNumber.eps}

theorem Der.mem {J : Ideal A} {x : DualNumber A} (h : x.fst ∈ J) : x ∈ ideal J := by
  rw [show x = algebraMap A _ x.fst + inl x.snd * DualNumber.eps by ext <;> simp [algebraMap_eq_inl]]
  exact Submodule.add_mem_sup (Ideal.mem_map_of_mem _ h) (Ideal.mem_span_singleton'.2 ⟨_, rfl⟩)

theorem Der.complete {J : Ideal A} [c : IsAdicComplete J A] (h : J.FG) : IsAdicComplete (ideal J) (DualNumber A) := by
  have e (I : Ideal A) (x y : A × A) : x ≡ y [SMOD (I • ⊤ : Submodule A _)] ↔
      x.1 ≡ y.1 [SMOD (I • ⊤ : Submodule A _)] ∧ x.2 ≡ y.2 [SMOD (I • ⊤ : Submodule A _)] := by
    simp only [SModEq.sub_mem]
    refine ⟨fun h => ⟨Submodule.smul_top_le_comap_smul_top I (.fst A A A) h, Submodule.smul_top_le_comap_smul_top I (.snd A A A) h⟩, fun h => ?_⟩
    rw [← Prod.fst_add_snd (x - y)]
    exact add_mem (Submodule.smul_top_le_comap_smul_top I (.inl A A A) h.1) (Submodule.smul_top_le_comap_smul_top I (.inr A A A) h.2)
  have : IsAdicComplete J (A × A) :=
    { haus' := fun x h => Prod.ext (c.haus' _ fun n => ((e ..).1 (h n)).1) (c.haus' _ fun n => ((e ..).1 (h n)).2)
      prec' := fun f h => by
        obtain ⟨a, ha⟩ := c.prec' (fun n => (f n).1) fun l => ((e ..).1 (h l)).1
        obtain ⟨b, hb⟩ := c.prec' (fun n => (f n).2) fun l => ((e ..).1 (h l)).2
        exact ⟨(a, b), fun n => (e ..).2 ⟨ha n, hb n⟩⟩ }
  have : IsAdicComplete (J.map (algebraMap A (DualNumber A))) (DualNumber A) := 
    (fun (B : Type) [CommRing B] [Algebra A B] (h : IsAdicComplete J B) => (IsAdicComplete.map_algebraMap_iff (S := B) J B).2 h) (DualNumber A) this
  exact ArtinSoluble.Iwasawa.Adic.isAdicComplete_of_le_radical (sup_le Ideal.le_radical ((Ideal.span_singleton_le_iff_mem _).2 ⟨2, by simp⟩))
    (Submodule.FG.sup (h.map _) (Submodule.fg_span_singleton _))

variable {p : ℕ} [Fact p.Prime] {G Λ : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing Λ] [PComplete p Λ] [IsNoetherianRing Λ]
open Iwasawa

omit [PComplete p Λ] [IsNoetherianRing Λ] in
theorem Der.exists_eval [IsNoetherianRing A] (J : Ideal A) [IsAdicComplete J A] (hp : (p : A) ∈ J) (u : G →* A) (h : ∀ g, u g - 1 ∈ J)
    (a : G →* Multiplicative Λ) (i : Λ →+* A) : ∃ F : Iwasawa Λ G →+* DualNumber A,
    (∀ c, (F (algebraMap Λ _ c)).fst = i c ∧ (F (algebraMap Λ _ c)).snd = 0) ∧ ∀ g, (F (of Λ g)).fst = u g ∧ (F (of Λ g)).snd = i (a g).toAdd * u g := by
  have := complete J.fg_of_isNoetherianRing
  obtain ⟨χ, hχ⟩ := char u a i
  have c : AdicCont (ideal J) χ := .of_sub_one_mem (p := p) (mem hp) fun g => mem (by rw [fst_sub, (hχ g).1]; exact h g)
  exact ⟨eval ((inlHom A A).comp i) (ideal J) χ c, by simp, by simpa⟩

include p in
theorem Der.iwasawa (a : G →* Multiplicative Λ) (j : Iwasawa Λ G →+* A) : ∃ F : Iwasawa Λ G →+* DualNumber A, (∀ x, (F x).fst = j x) ∧
    (∀ c, (F (algebraMap Λ _ c)).snd = 0) ∧ ∀ g, (F (of Λ g)).snd = j (algebraMap Λ _ (a g).toAdd * of Λ g) := by
  have hp : (p : Iwasawa Λ G) ∈ pIdeal p Λ G := 
    map_natCast (algebraMap Λ (Iwasawa Λ G)) p ▸ Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
  obtain ⟨F, F1, F2⟩ := exists_eval (pIdeal p Λ G) hp (of Λ (G := G)) (of_sub_one_mem_adicIdeal _) a (algebraMap Λ _)
  have e := ringHom_ext' (F := .id (Iwasawa Λ G)) (F' := re.comp F) (pIdeal p Λ G) hp (of_sub_one_mem_adicIdeal _) (fun c => (F1 c).1.symm) fun g => (F2 g).1.symm
  obtain ⟨k, hk⟩ := Der.map j
  refine ⟨k.comp F, ?_⟩
  simp only [RingHom.comp_apply, hk, F1, F2, j.map_zero, implies_true, and_true]
  exact fun x => congrArg j (RingHom.congr_fun e x).symm

omit [IsNoetherianRing Λ] in
theorem Der.of_hom [Algebra Λ A] (F : A →+* DualNumber A) (h : ∀ x, (F x).fst = x) (k : ∀ c, (F (algebraMap Λ A c)).snd = 0) :
    ∃ d : Derivation Λ A A, ∀ x, d x = (F x).snd :=
  ⟨.mk' ⟨⟨fun x => (F x).snd, by simp⟩, by simp [Algebra.smul_def, h, k]⟩ (by simp [h, mul_comm]), fun _ => rfl⟩

theorem Edge.exists_derivation [IsLocalRing Λ] (E : Edge p G) (a : G →* Multiplicative Λ) :
    ∃ d : Derivation Λ (E.𝔸 Λ) (E.𝔸 Λ), ∀ g, d (E.univ Λ g) = algebraMap Λ (E.𝔸 Λ) (a g).toAdd * E.univ Λ g := by
  obtain ⟨F, F1, F2, F3⟩ := Der.iwasawa (p := p) a (algebraMap _ (E.𝔸 Λ))
  have := Der.complete (J := E.𝕀 Λ) ((E.I Λ).fg_of_isNoetherianRing.map _)
  obtain ⟨ψ, hψ⟩ := Bdry.exists_lift (I := E.I Λ) (T := E.T Λ) (Der.ideal (E.𝕀 Λ)) F
    (Ideal.map_le_iff_le_comap.2 fun x m => Der.mem (by rw [F1]; exact Ideal.mem_map_of_mem _ m))
    (isUnit_iff_isUnit_fst.2 (by rw [F1]; exact E.isUnit_of_sub_mem E.γ_mem E.ℓ_γ (by simp [T])))
  have e : .id _ = Der.re.comp ψ := Bdry.hom_ext (E.𝕀 Λ) (fun _ m => Ideal.mem_map_of_mem (algebraMap (Iwasawa Λ G) _) m) (by simp [hψ, F1])
  obtain ⟨d, hd⟩ := Der.of_hom (Λ := Λ) ψ (RingHom.congr_fun e.symm) fun c => by rw [IsScalarTower.algebraMap_apply Λ (Iwasawa Λ G), hψ, F2]
  exact ⟨d, fun g => by rw [hd, coe_univ, hψ, F3, map_mul, ← IsScalarTower.algebraMap_apply]⟩

end ArtinSoluble.L
