import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Setting

namespace ArtinSoluble.G
open R Function
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' : LimitField p} {ι ι' σ : Type} [Fintype σ]
  {χ : C.UnitValuedFunctions} {η : σ → C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {π : ι' → ι} {v : Place p} {S T : Set (Place p)}

theorem Artin.card_le_index {G O : Type} [Group G] [CommRing O] [IsDomain O] (N : Subgroup G) [N.FiniteIndex] {ψ : σ → G →* Oˣ}
    (inj : Injective ψ) (h : ∀ s, N ≤ (ψ s).ker) : Fintype.card σ ≤ N.index := by
  have := Fintype.ofFinite (G ⧸ N)
  have li : LinearIndependent O fun s (q : G ⧸ N) => (ψ s q.out : O) := by
    refine .of_comp (LinearMap.funLeft O O (QuotientGroup.mk (s := N))) ?_
    have := (linearIndependent_monoidHom G O).comp (fun s => (Units.coeHom O).comp (ψ s))
      fun s t e => inj (MonoidHom.ext fun g => Units.ext (DFunLike.congr_fun e g))
    refine (congrArg (fun f : σ → G → O => LinearIndependent O f) (funext₂ fun s g => ?_)).mp this
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N g
    simp [e, show ψ s n = 1 from h s n.2]
  simpa [Subgroup.index] using li.fintype_card_le_finrank

namespace Ctx.Dual
variable (h : C.Dual L L' η)

noncomputable def toHom (s : σ) : L.toSubgroup →* C.Oˣ := .mk' (η s ·) fun a b => h.mul s a a.2 b b.2

theorem toHom_inj : Injective h.toHom := fun s t e => h.inj s t fun g hg => DFunLike.congr_fun e ⟨g, hg⟩

theorem exists_toHom (ψ : L.toSubgroup →* C.Oˣ) (hψ : ∀ g : L.toSubgroup, ↑g ∈ L' → ψ g = 1) : ∃ s, h.toHom s = ψ := by
  by_contra! n
  have := (Artin.card_le_index (L'.toSubgroup.subgroupOf L) (ψ := Sum.elim h.toHom fun _ : Unit => ψ)
    (h.toHom_inj.sumElim (fun _ _ _ => rfl) fun s _ => n s) (Sum.forall.2 ⟨fun s g => h.triv s g, fun _ => hψ⟩)).trans h.card.ge
  simp at this

include h

theorem mem_of_forall {g} (hg : g ∈ L) (e : ∀ s, η s g = 1) : g ∈ L' := by
  by_contra n
  have lt : L'.toSubgroup.subgroupOf L < ⨅ s, (h.toHom s).ker :=
    SetLike.lt_iff_le_and_exists.2 ⟨le_iInf fun s g => h.triv s g, ⟨g, hg⟩, Subgroup.mem_iInf.2 e, n⟩
  have := Subgroup.finiteIndex_of_le lt.le
  exact ((Artin.card_le_index _ h.toHom_inj (iInf_le _)).trans_lt (Subgroup.index_strictAnti lt)).ne h.card

theorem isGaloisExt : IsGaloisExt L.toSubgroup L' := ⟨h.le, fun g hg x hx =>
  h.mem_of_forall (L.toSubgroup.mul_mem (mul_mem hg (h.le hx)) (inv_mem hg)) fun s =>
    Eq.trans (show h.toHom s (⟨g, hg⟩ * ⟨x, h.le hx⟩ * ⟨g, hg⟩⁻¹) = h.toHom s ⟨x, h.le hx⟩ by
      rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]) (h.triv s x hx)⟩

theorem card_value {g} (hg : g ∈ L) {d : ℕ} (hd : ∀ n, d ∣ n ↔ g ^ n ∈ L') {u : C.Oˣ} (hu : u ^ d = 1) :
    Nat.card {s // η s g = u} * d = Fintype.card σ := by
  let A : Subgroup (L.toSubgroup →* C.Oˣ) := ⨅ (x : L.toSubgroup) (_ : ↑x ∈ L'), (MonoidHom.eval x).ker
  have mem : ∀ ψ, ψ ∈ A ↔ ∀ x : L.toSubgroup, ↑x ∈ L' → ψ x = 1 := fun ψ => by simp only [A, Subgroup.mem_iInf]; rfl
  let e : σ ≃ A := .ofBijective (fun s => ⟨h.toHom s, (mem _).2 fun x => h.triv s x⟩)
    ⟨fun _ _ e => h.toHom_inj (congrArg Subtype.val e), fun ψ => (h.exists_toHom ψ.1 ((mem _).1 ψ.2)).imp fun _ e => Subtype.ext e⟩
  have := Finite.of_equiv _ e
  let E : A →* C.Oˣ := .mk' (fun ψ => ψ.1 ⟨g, hg⟩) fun _ _ => rfl
  have : Finite E.range := .of_surjective _ E.rangeRestrict_surjective
  have pw : ∀ (ψ : A) (n : ℕ), ψ.1 (⟨g, hg⟩ ^ n) = E ψ ^ n := fun ψ n => map_pow ψ.1 _ n
  have dv : d ∣ Nat.card E.range := (hd _).2 (h.mem_of_forall (pow_mem hg _) fun s =>
    (pw (e s) _).trans (congrArg Subtype.val (pow_card_eq_one' (x := E.rangeRestrict (e s)))))
  have : NeZero d := ⟨ne_zero_of_dvd_ne_zero Nat.card_pos.ne' dv⟩
  have le : Nat.card (rootsOfUnity d C.O) ≤ d := by simpa only [Fintype.card_eq_nat_card] using card_rootsOfUnity C.O d
  have ge := Nat.le_of_dvd Nat.card_pos dv
  have eq : E.range = rootsOfUnity d C.O := Subgroup.eq_of_le_of_card_ge (by
    rintro _ ⟨ψ, rfl⟩; exact (pw ψ d).symm.trans ((mem _).1 ψ.2 _ ((hd d).1 dvd_rfl))) (le.trans ge)
  obtain ⟨ψ, rfl⟩ := eq.ge hu
  rw [← eq] at le
  rw [Fintype.card_eq_nat_card, Nat.card_congr e, ← E.ker.card_mul_index, Subgroup.index_ker, le.antisymm ge]
  exact congrArg (· * d) (Nat.card_congr ((e.subtypeEquiv fun _ => Iff.rfl).trans (E.fiberEquivKer ψ)))

omit h in
theorem exists_bool (h : C.Dual D.K D.Kω η) : ∃ b : σ ≃ Bool, ∀ s, ∀ g ∈ D.K, (cond (b s) (η s * C.om) (η s)) g = 1 := by
  let o : 𝔾 p →* C.Oˣ := (Units.map (Int.castRingHom C.O).toMonoidHom).comp D.ω
  choose s hs using fun b : Bool => h.exists_toHom (cond b (o.comp (Subgroup.subtype _))⁻¹ 1) fun g hg => by
    cases b <;> simp [o, (D.mem_Kω.1 hg).2]
  have e : ∀ b, ∀ g ∈ D.K, η (s b) g = cond b (C.om g)⁻¹ 1 := fun b g hg =>
    (DFunLike.congr_fun (hs b) ⟨g, hg⟩).trans (by cases b <;> rfl)
  have bij : Bijective s := by
    refine (Fintype.bijective_iff_injective_and_card s).2 ⟨Bool.injective_iff.2 fun n => ?_, (h.card.trans ?_).symm⟩
    · have := e false _ D.σ_mem_K
      rw [n, e true _ D.σ_mem_K] at this
      have := congrArg Units.val (inv_eq_one.1 this)
      norm_num [om] at this
    · refine Subgroup.index_eq_two_iff.2 ⟨⟨_, D.σ_mem_K⟩, fun g => ?_⟩
      have m : ∀ x, x ∈ D.Kω.toSubgroup.subgroupOf D.K ↔ D.ω x.1 = 1 := fun x => D.mem_Kω.trans (and_iff_right x.2)
      rcases Int.units_eq_one_or (D.ω g) with e | e <;> simp [m, e]
  refine ⟨(Equiv.ofBijective s bij).symm, bij.2.forall.2 fun b g hg => ?_⟩
  cases b <;> simp [e _ g hg]

end Ctx.Dual
end ArtinSoluble.G
