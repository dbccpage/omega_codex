import Gln.ArtinConjecture.AllFields.Monodromy.AmpleLevels
namespace ArtinAllFields.Fld.Lev
open ArtinSoluble Function Subgroup BaseChange₃ BaseChange₃.UnitsAndCharacters
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {a : S.H}

theorem L.exists_pow (f : F.F1) (l : S.L) (s : Surjective S.art) (n : ℕ) (ha : a ∈ S.U) (y : S.H) (d : IsOfFinOrder (a / y ^ p ^ n)) :
    ∃ t ∈ zpowers (root S), ∃ b ∈ S.U, a = t * b ^ p ^ n := by
  have fin : IsOfFinOrder (root S) := isOfFinOrder_iff_pow_eq_one.2 ⟨_, (one_lt_q F).le, S.ext_proj fun v => rt_pow_q_eq_one v.1⟩
  induction n generalizing a with
  | zero => exact ⟨1, one_mem _, a, ha, by simp⟩
  | succ n ih =>
    simp only [pow_succ, pow_mul] at d ⊢
    generalize y ^ p ^ n = y at d ih
    have r (k : ℕ) := mul_mem (pow_mem (root_mem (S := S)) k) ha
    have ku (k : ℕ) (g) : S.kummerClass (root S ^ k * a) g = k * F.σ g + S.kummerClass a g := by
      rw [kummerClass_mul s (pow_mem root_mem k) ha, kummerClass_pow₂ s root_mem, rel_root.kum_eq_of_rel s root_mem]; simp
    have van (k : ℕ) {w} (hw : w ∈ S) (e : S.proj ⟨_, S.prime_mem_primes.2 hw⟩ (root S ^ k * (a / y ^ p)) = 1) : Van (S.kummerClass (root S ^ k * a)) w :=
      van_of_prime (isKummer_kummerClass s (r k)).1.1 (F.prime_place _) ((van_kummerClass_iff_exists_pow_eq s (r k) ⟨_, S.prime_mem_primes.2 hw⟩).2
        ⟨S.proj ⟨_, S.prime_mem_primes.2 hw⟩ y, by rw [← mul_div_assoc, map_div, div_eq_one, map_pow] at e; exact e.symm⟩)
    obtain ⟨c, e⟩ := l _ (isKummer_kummerClass s ha).1 (fun w hw k => by
      have := van 0 hw (by
        rw [pow_zero, one_mul]; exact free_deep (F.mover_smul w ▸ k.smul (F.mover_mem w)) _ ((S.proj ⟨_, S.prime_mem_primes.2 hw⟩).toMonoidHom.isOfFinOrder d))
      rwa [pow_zero, one_mul] at this) fun w hw => by
      have m : w ∈ S := S.isLevel.pPlaces_subset hw
      obtain ⟨k, hk⟩ := (isOfFinOrder_rt _).mem_powers_iff_mem_zpowers.2
        ((torsion_witness (witness_place (f w hw))).le ((S.proj ⟨_, S.prime_mem_primes.2 m⟩).toMonoidHom.isOfFinOrder d).inv)
      refine ⟨-k, fun g hg => ?_⟩
      have := van k m (by
        rw [map_mul, map_pow, proj_root]
        exact mul_eq_one_iff_eq_inv.2 hk) g hg
      rw [ku] at this
      linear_combination this
    obtain ⟨b, hb, k⟩ := (kummerClass_eq_zero_iff s (r (-c).val)).1 (by ext; simp [ku, e])
    obtain ⟨u, hu, x, hx, rfl⟩ := ih hb (.of_pow (by rw [div_pow, k, mul_div_assoc]; exact fin.pow.mul d) hp.out.ne_zero)
    exact ⟨_, mul_mem (inv_mem (npow_mem_zpowers _ (-c).val)) (pow_mem hu p), x, hx, by rw [mul_assoc, ← mul_pow, k, inv_mul_cancel_left]⟩

theorem Ample.of_f1 (f : F.F1) (l : S.L) : S.Ample := by
  refine ⟨E.P_nonempty.imp fun w h => ⟨h, f w (E.P_subset h)⟩, E.nonempty_Pbar.imp fun w h => ⟨h, f w (E.Pbar_subset_pPlaces h)⟩, ?_, l, .inl f⟩
  obtain ⟨v, hv⟩ : ∃ v : S.primes, F.IsWitness v.1.place :=
    let ⟨w, a⟩ := E.P_nonempty; ⟨⟨_, S.prime_mem_primes.2 (S.isLevel.pPlaces_subset (E.P_subset a))⟩, witness_place (f w (E.P_subset a))⟩
  have s : Surjective S.art := art_surjective_iff_homs_eq_zero.2 fun η m z => by
    obtain ⟨c, rfl⟩ := l η m (fun w a _ => z w a) fun w a => ⟨0, fun g h => (z w (S.isLevel.pPlaces_subset a) g h).trans (zero_mul _).symm⟩
    obtain ⟨g, hg, ne⟩ := hv
    rw [show c = 0 from (mul_eq_zero.1 (z _ (S.mem_primes.1 v.2) g hg)).resolve_right ne, zero_smul]
  have o : orderOf (root S) = F.q := (orderOf_dvd_of_pow_eq_one (S.ext_proj fun v => rt_pow_q_eq_one v.1)).antisymm
    ((orderOf_rootOfUnity (not_deep hv)).symm.dvd.trans (orderOf_map_dvd (S.proj v).toMonoidHom (root S)))
  have fin : IsOfFinOrder (root S) := orderOf_pos_iff.1 (o ▸ (one_lt_q F).le)
  have fin' : IsOfFinOrder (⟨_, root_mem⟩ : S.U) := orderOf_pos_iff.1 (by rw [Subgroup.orderOf_mk]; exact fin.orderOf_pos)
  refine ⟨exists_section S.art s fun n x hx => ?_, ⟨_, fin'⟩, fun a => ?_⟩
  · obtain ⟨_, ⟨k, rfl⟩, b, hb, e⟩ := l.exists_pow f s n (S.mem_U.2 hx) x (by simp)
    have e' : S.proj v (x / b) ^ p ^ n = rt v.1 ^ k := by rw [← map_pow, div_pow, e]; simp
    obtain ⟨j, hj : rt v.1 ^ j = _⟩ := (torsion_witness hv).le (x := S.proj v (x / b))
      (IsOfFinOrder.of_pow (e' ▸ (isOfFinOrder_rt v.1).zpow) (pow_ne_zero n hp.out.ne_zero))
    refine ⟨root S ^ j * b, S.mem_U.1 (mul_mem (zpow_mem root_mem j) hb), ?_⟩
    rw [← hj, ← zpow_natCast, ← zpow_mul, zpow_eq_zpow_iff_modEq, orderOf_rootOfUnity (not_deep hv), ← o,
      ← zpow_eq_zpow_iff_modEq, zpow_mul, zpow_natCast] at e'
    rw [mul_pow, e', e]
  · obtain ⟨k, e⟩ : a.1.1 ∈ zpowers (root S) := mem_zpowers_of_chars fin fun n χ c z => by
      obtain ⟨_, ⟨k, rfl⟩, b, -, e⟩ := l.exists_pow f s n a.1.2 1 (by rw [one_pow, div_one]; exact S.U.subtype.isOfFinOrder a.2)
      rw [e]
      rw [additiveCharacter_mul c, additiveCharacter_zpow c, additiveCharacter_pow c, z, ZMod.natCast_self]; simp
    exact ⟨k, Subtype.ext (Subtype.ext e)⟩

theorem Ample.mono (hS : S.Ample) (h : S.DeepLE T) : T.Ample :=
  hS.cases.elim (fun f => .of_f1 f fun η m z => hS.l η (homs_iff_mu.2 (UnitsAndCharacters.lower (homs_iff_mu.1 m) fun w a b =>
    ⟨w, rfl, fun g hg => z w a (h.deep w a b) g (w.I_le_D hg)⟩)) fun w a => z w (h.le a)) fun l => (UnitsAndCharacters.full_mono ⟨hS.1, hS.2, l⟩ h).ample

theorem Ample.anti (hT : T.Ample) (le : S ≤ T) (all : ∀ w ∈ T, w.IsDeep F.G → w ∈ S) : S.Ample :=
  hT.cases.elim (fun f => .of_f1 f fun η m k => hT.l η (S.homs_mono le m) fun w m e => k w (all w m e) e)
    fun l => Full.ample ⟨hT.1, hT.2, fun η m k => l η (S.homs_mono le m) fun w m e => k w (all w m e) e⟩

end ArtinAllFields.Fld.Lev
