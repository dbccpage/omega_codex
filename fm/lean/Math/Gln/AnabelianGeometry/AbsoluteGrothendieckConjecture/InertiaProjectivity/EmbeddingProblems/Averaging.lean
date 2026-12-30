import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.EmbeddingProblems.EquivariantSetLift

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding

theorem avg_of_sect {G P' P : Type} [Group G] [Group P'] [Group P] [Finite P'] (q : P' →* P)
    (hab : ∀ a ∈ q.ker, ∀ b ∈ q.ker, a * b = b * a) (G₁ : Subgroup G) [G₁.FiniteIndex]
    (hcop : (Nat.card q.ker).Coprime G₁.index) (φ : G →* P) (φ₁ : G₁ →* P')
    (t : G → P') (ht : ∀ g, q (t g) = φ g) (ht₁ : ∀ (g : G) (x : G₁), t (g * x) = t g * φ₁ x)
    (N : Subgroup G) (hNn : N.Normal) (htN : ∀ g, ∀ n ∈ N, t (g * n) = t g) :
    ∃ φ' : G →* P', (∀ g, q (φ' g) = φ g) ∧ ∀ n ∈ N, φ' n = 1 := by
  classical
  let _ : CommGroup q.ker :=
    { (inferInstance : Group q.ker) with mul_comm := fun a b => Subtype.ext (hab a a.2 b b.2) }
  have : Fintype (G ⧸ G₁) := Fintype.ofFinite _
  have hcm : ∀ g k, t g * t k * (t (g * k))⁻¹ ∈ q.ker := fun g k => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, ht, ht, ht, map_mul, mul_inv_cancel]
  let c : G → G → q.ker := fun g k => ⟨t g * t k * (t (g * k))⁻¹, hcm g k⟩
  let act : G → q.ker →* q.ker := fun g => (MulAut.conjNormal (t g)).toMonoidHom
  have hact : ∀ g (a : q.ker), ((act g a : q.ker) : P') = t g * a * (t g)⁻¹ := fun g a => rfl
  have hcinv : ∀ g a b : G, (a : G ⧸ G₁) = (b : G ⧸ G₁) → c g a = c g b := by
    intro g a b hab'
    have hm : a⁻¹ * b ∈ G₁ := QuotientGroup.eq.mp hab'
    have hb : b = a * ((⟨_, hm⟩ : G₁) : G) := by simp
    apply Subtype.ext
    show t g * t a * (t (g * a))⁻¹ = t g * t b * (t (g * b))⁻¹
    rw [hb, ← mul_assoc g, ht₁, ht₁]
    group
  have hcoc : ∀ g h k, c g h * c (g * h) k = act g (c h k) * c g (h * k) := by
    intro g h k
    apply Subtype.ext
    show (t g * t h * (t (g * h))⁻¹) * (t (g * h) * t k * (t (g * h * k))⁻¹)
      = (t g * (t h * t k * (t (h * k))⁻¹) * (t g)⁻¹) * (t g * t (h * k) * (t (g * (h * k)))⁻¹)
    rw [mul_assoc g h k]
    group
  let ct : G → G ⧸ G₁ → q.ker := fun g x => c g x.out
  have hct : ∀ g k x, c g k * ct (g * k) x = act g (ct k x) * ct g (k • x) := by
    intro g k x
    have h3 : ct g (k • x) = c g (k * x.out) := by
      apply hcinv
      rw [QuotientGroup.out_eq']
      conv_lhs => rw [← QuotientGroup.out_eq' x]
      rfl
    rw [h3]
    exact hcoc g k x.out
  have hprod := embedding_avg_prod act c ct hct
  have hidx : Fintype.card (G ⧸ G₁) = G₁.index := by
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  obtain ⟨B, hB⟩ := exists_zpow_pow_eq_self_of_coprime_card (M := q.ker) G₁.index hcop
  let β : G → q.ker := fun g => (∏ x, ct g x) ^ B
  have hβ : ∀ g k, c g k * β (g * k) = act g (β k) * β g := by
    intro g k
    have h4 := congrArg (fun a => a ^ B) (hprod g k)
    simp only [mul_zpow, hidx, hB, ← map_zpow] at h4
    exact h4
  have hinv : ∀ g k, (β (g * k))⁻¹ = (β g)⁻¹ * (act g (β k))⁻¹ * c g k := by
    intro g k
    have h5 : c g k = act g (β k) * β g * (β (g * k))⁻¹ := eq_mul_inv_of_mul_eq (hβ g k)
    rw [h5]
    group
  have hmul : ∀ g k, ((β (g * k) : q.ker) : P')⁻¹ * t (g * k)
      = (((β g : q.ker) : P')⁻¹ * t g) * (((β k : q.ker) : P')⁻¹ * t k) := by
    intro g k
    have h6 : ((β (g * k) : q.ker) : P')⁻¹
        = ((β g : q.ker) : P')⁻¹ * (t g * (β k : q.ker) * (t g)⁻¹)⁻¹
          * (t g * t k * (t (g * k))⁻¹) := congrArg Subtype.val (hinv g k)
    rw [h6]
    group
  refine ⟨MonoidHom.mk' (fun g => ((β g : q.ker) : P')⁻¹ * t g) hmul, fun g => ?_, fun n hn => ?_⟩
  · show q (((β g : q.ker) : P')⁻¹ * t g) = φ g
    rw [map_mul, map_inv, MonoidHom.mem_ker.mp (β g).2, inv_one, one_mul, ht]
  · have ht1 : t n = t 1 := by
      have := htN 1 n hn
      rwa [one_mul] at this
    have hc1 : ∀ k, c n k = c 1 k := by
      intro k
      apply Subtype.ext
      show t n * t k * (t (n * k))⁻¹ = t 1 * t k * (t (1 * k))⁻¹
      have h7 : n * k = k * (k⁻¹ * n * k) := by group
      have h8 : k⁻¹ * n * k ∈ N := by
        have := hNn.conj_mem n hn k⁻¹
        rwa [inv_inv] at this
      rw [h7, htN k _ h8, one_mul, ht1]
    have hβ1 : β n = β 1 := by
      show (∏ x, c n (Quotient.out x)) ^ B = (∏ x, c 1 (Quotient.out x)) ^ B
      simp only [hc1]
    have h9 : (MonoidHom.mk' (fun g => ((β g : q.ker) : P')⁻¹ * t g) hmul) n
        = (MonoidHom.mk' (fun g => ((β g : q.ker) : P')⁻¹ * t g) hmul) 1 := by
      show ((β n : q.ker) : P')⁻¹ * t n = ((β 1 : q.ker) : P')⁻¹ * t 1
      rw [hβ1, ht1]
    rw [h9, map_one]

theorem exists_lift_of_lift_on_coprime_index {G P' P : Type} [Group G] [Group P'] [Group P] [Finite P'] (q : P' →* P)
    (hq : Function.Surjective q) (hab : ∀ a ∈ q.ker, ∀ b ∈ q.ker, a * b = b * a)
    (G₁ : Subgroup G) [G₁.FiniteIndex] (hcop : (Nat.card q.ker).Coprime G₁.index) (φ : G →* P)
    (φ₁ : G₁ →* P') (h₁ : ∀ x : G₁, q (φ₁ x) = φ x) (N : Subgroup G) (hNn : N.Normal)
    (hN : ∀ n (_ : n ∈ N), ∃ hn' : n ∈ G₁, φ₁ ⟨n, hn'⟩ = 1) :
    ∃ φ' : G →* P', (∀ g, q (φ' g) = φ g) ∧ ∀ n ∈ N, φ' n = 1 := by
  obtain ⟨t, ht, ht₁⟩ := avg_sect q hq G₁ φ φ₁ h₁
  refine avg_of_sect q hab G₁ hcop φ φ₁ t ht ht₁ N hNn (fun g n hn => ?_)
  obtain ⟨hn', h⟩ := hN n hn
  have := ht₁ g ⟨n, hn'⟩
  rw [h, mul_one] at this
  exact this

end AbsoluteGrothendieck.InertiaProjectiveLifting.CentralGaschutzEmbedding
